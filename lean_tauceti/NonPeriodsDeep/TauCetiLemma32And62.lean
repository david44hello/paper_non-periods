-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.SimplyConnected
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Normal
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Isogeny.Source
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
public import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.Representation.SubspaceStabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint

/-!
# Connected kernels and the stabilizer of Hodge tensors

Affine groups are expressed by their coordinate Hopf algebras, so arrows
reverse. The kernel argument takes the quotient diagram and its isogenies
as input. The normality argument uses the action on comodules over each
value algebra. The generation argument takes the block data on geometric
points and recovers equality of the closed subgroup schemes.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep

open CategoryTheory TauCeti
open TauCeti.CommHopfAlgCat
open scoped MatrixGroups TensorProduct
universe u
variable {k : Type u} [Field k]


/-! ## The two isogenies -/

/-- For a finite ring extension of domains, a retraction is an inverse.
Indeed its kernel and the zero prime lie over the same prime. -/
private theorem finite_section_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] (f : A →+* B) (g : B →+* A)
    (hf : f.Finite) (hg : Function.LeftInverse g f) : Function.Surjective f := by
  let : Algebra A B := f.toAlgebra
  let : Module.Finite A B := hf
  let : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hker : RingHom.ker g = ⊥ := by
    symm
    apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ bot_le
    ext x
    change f x = 0 ↔ g (f x) = 0
    rw [hg x, map_eq_zero_iff f hg.injective]
  have hi := (RingHom.injective_iff_ker_eq_bot g).mpr hker
  exact fun b => ⟨g b, hi (hg (g b))⟩

private theorem torus_domain [IsAlgClosed k] (T : FiniteTypeCommHopfAlgCat.{u,u} k)
    (ht : torusCommHopfAlgProperty k T) : IsDomain T.obj := by
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff k T).mp
    ((torusCommHopfAlgProperty_iff_split k T).mp ht)
  let D := DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin n)))
  let : IsDomain D.obj := inferInstanceAs
    (IsDomain (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))))
  exact Function.Injective.isDomain (α := D.obj) e.inv.hom.hom
    (ConcreteCategory.bijective_of_isIso e.inv.hom).1

/-- A section of the isogeny of tori forces degree one. No choice of
generators for the two character lattices is needed. -/
theorem torus_isogeny_with_section [IsAlgClosed k]
    {T U : FiniteTypeCommHopfAlgCat.{u,u} k}
    (hT : torusCommHopfAlgProperty k T) (hU : torusCommHopfAlgProperty k U)
    (t : T.obj ⟶ U.obj) (ht : IsIsogeny t)
    (s : U.obj ⟶ T.obj) (hs : t ≫ s = 𝟙 T.obj) : IsIso t := by
  let : IsDomain T.obj := torus_domain T hT
  let : IsDomain U.obj := torus_domain U hU
  apply ht.isIso_iff_surjective.mpr
  apply finite_section_surjective t.hom.toAlgHom.toRingHom s.hom.toAlgHom.toRingHom ht.finite
  intro x
  exact congrArg (fun f : T.obj ⟶ T.obj => f.hom x) hs

/-- In characteristic zero, connectedness of the covering group supplies
both centrality and semisimplicity. Simple connectivity is used only on the target. -/
theorem derived_isogeny_iso [CharZero k]
    {D : SemisimpleCommHopfAlgCat.{u} k} {E : FiniteTypeCommHopfAlgCat.{u,u} k}
    (hD : simplyConnectedSemisimpleCommHopfAlgProperty k D)
    (hE : geometricallyConnectedCommHopfAlgProperty k E.obj)
    (d : D.obj.obj ⟶ E.obj) (hd : IsIsogeny d) : IsIso d := by
  have hc := hd.isCentralIsogeny_of_charZero hE
  have hs : Algebra.Smooth k E.obj :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k E.obj)
  have he : semisimpleCommHopfAlgProperty k E :=
    semisimpleCommHopfAlgProperty.of_isIsogeny D.property d hd hs hE
  let E' : SemisimpleCommHopfAlgCat.{u} k := ⟨E, he⟩
  let f : D ⟶ E' := ObjectProperty.homMk (ObjectProperty.homMk d)
  exact hd.isIso_iff_surjective.mpr (hD.surjective f hc)

/-! ## Lemma 3.2. The kernel of the original projection -/

abbrev Points (H : CommHopfAlgCat.{u} k) (A : CommAlgCat.{u} k) :=
  ↥(HopfAlgebra.points (R := k) (H := H) A)

/-- The group homomorphism on points is contravariant in the coordinates. -/
abbrev atPoints {H J : CommHopfAlgCat.{u} k} (f : H ⟶ J) (A : CommAlgCat.{u} k) :
    Points J A →* Points H A :=
  ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A).hom

variable {H J P : CommHopfAlgCat.{u} k}

private theorem points_comp (f : H ⟶ P) (q : P ⟶ J) (A : CommAlgCat.{u} k)
    (x : Points J A) : atPoints (f ≫ q) A x = atPoints f A (atPoints q A x) := rfl

private theorem points_injective (i : H ⟶ J) (hi : Function.Surjective i.hom)
    (A : CommAlgCat.{u} k) : Function.Injective (atPoints i A) := by
  intro x y hxy
  apply WithConv.ofConv_injective
  ext z
  obtain ⟨w, rfl⟩ := hi z
  exact congrArg (fun g : Points H A => g.ofConv w) hxy

/-- Injectivity passes from the derived and toric arrows to the middle
arrow of the quotient diagram. Exactness is needed only on the source. -/
theorem quotient_diagram_injective
    {D E T U : CommHopfAlgCat.{u} k}
    (f : H ⟶ P) (i : H ⟶ D) (j : P ⟶ E) (a : T ⟶ H) (b : U ⟶ P)
    (d : D ⟶ E) (t : T ⟶ U) (hi : Function.Surjective i.hom)
    (hd : Function.Surjective d.hom) (ht : Function.Surjective t.hom)
    (left : f ≫ j = i ≫ d) (right : a ≫ f = t ≫ b)
    (exactRow : ∀ A : CommAlgCat.{u} k, (atPoints b A).ker ≤ (atPoints j A).range)
    (A : CommAlgCat.{u} k) : Function.Injective (atPoints f A) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hb : atPoints b A x = 1 := by
    apply points_injective t ht A
    rw [map_one, ← points_comp, ← right, points_comp, hx, map_one]
  obtain ⟨y, rfl⟩ := exactRow A (show x ∈ (atPoints b A).ker from hb)
  rw [← points_comp, left, points_comp] at hx
  have hy : y = 1 := points_injective d hd A
    (points_injective i hi A (by rw [map_one, map_one]; exact hx))
  rw [hy, map_one]

/-- A closed subgroup containing every point has zero defining ideal.
Testing the universal point suffices, even for nonreduced coordinates. -/
theorem ideal_eq_bot_of_all_points (H : CommHopfAlgCat.{u} k) (I : HopfIdeal k H)
    (h : ∀ (A : CommAlgCat.{u} k) (x : Points H A), x ∈ quotientPointsSubgroup H I A) :
    I = ⊥ := by
  let A := CommAlgCat.of k H
  let x : Points H A := WithConv.toConv (AlgHom.id k H)
  apply eq_bot_iff.mpr
  intro r hr
  exact HopfIdeal.mem_bot.mpr ((mem_quotientPointsSubgroup_iff H I A x).mp (h A x) r hr)

/-- A faithful residual map forces the kernel to be its own identity
component. The quotient hypothesis only asks that a kernel point killed by
the quotient belong to the identity component. -/
theorem connected_kernel_of_residual [IsAlgClosed k] [Algebra.FiniteType k J]
    (f : H ⟶ P) (q : P ⟶ J)
    (hq : HopfAlgebra.identityComponentHopfIdeal (k := k)
      (H := quotient J (kernelHopfIdeal (f ≫ q))) ≤
      kernelHopfIdeal (q ≫ mkQuotient J (kernelHopfIdeal (f ≫ q))))
    (hf : ∀ A : CommAlgCat.{u} k, Function.Injective (atPoints f A)) :
    ConnectedSpace (PrimeSpectrum (quotient J (kernelHopfIdeal (f ≫ q)))) := by
  apply (HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace (k := k)).mp
  apply eq_bot_iff.mpr
  refine hq.trans (ideal_eq_bot_of_all_points _ _ ?_).le
  intro A x
  rw [quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
  change atPoints (q ≫ mkQuotient J (kernelHopfIdeal (f ≫ q))) A x = 1
  rw [points_comp]
  apply hf A
  rw [map_one, ← points_comp]
  have hx := quotientPointsHom_mem_quotientPointsSubgroup J (kernelHopfIdeal (f ≫ q)) A x
  rw [quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor] at hx
  exact hx

/-- Lemma 3.2 for a quotient by the neutral component of the kernel.
The input diagram comprises a connected derived cover, an isogeny with
simply connected semisimple target, and a torus isogeny split by the Tate
cocharacter. Neither injectivity of the quotient map to the target nor
connectedness of the original kernel is assumed. -/
theorem lemma_3_2_connected_kernel [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k J]
    {D : SemisimpleCommHopfAlgCat.{u} k} {E T U : FiniteTypeCommHopfAlgCat.{u,u} k}
    (f : H ⟶ P) (q : P ⟶ J)
    (hq : HopfAlgebra.identityComponentHopfIdeal (k := k)
      (H := quotient J (kernelHopfIdeal (f ≫ q))) ≤
      kernelHopfIdeal (q ≫ mkQuotient J (kernelHopfIdeal (f ≫ q))))
    (i : H ⟶ D.obj.obj) (j : P ⟶ E.obj) (a : T.obj ⟶ H) (b : U.obj ⟶ P)
    (hi : Function.Surjective i.hom)
    (hD : simplyConnectedSemisimpleCommHopfAlgProperty k D)
    (hE : geometricallyConnectedCommHopfAlgProperty k E.obj)
    (d : D.obj.obj ⟶ E.obj) (hd : IsIsogeny d)
    (hT : torusCommHopfAlgProperty k T) (hU : torusCommHopfAlgProperty k U)
    (t : T.obj ⟶ U.obj) (ht : IsIsogeny t)
    (μ : P ⟶ T.obj) (sectionEq : (a ≫ f) ≫ μ = 𝟙 T.obj)
    (left : f ≫ j = i ≫ d) (right : a ≫ f = t ≫ b)
    (exactRow : ∀ A : CommAlgCat.{u} k, (atPoints b A).ker ≤ (atPoints j A).range) :
    ConnectedSpace (PrimeSpectrum (quotient J (kernelHopfIdeal (f ≫ q)))) := by
  rw [right, Category.assoc] at sectionEq
  have dIso := derived_isogeny_iso hD hE d hd
  have tIso := torus_isogeny_with_section hT hU t ht (b ≫ μ) sectionEq
  exact connected_kernel_of_residual f q hq
    (quotient_diagram_injective f i j a b d t hi
      (hd.isIso_iff_surjective.mp dIso) (ht.isIso_iff_surjective.mp tIso) left right exactRow)

/-! ## Lemma 6.1. Normality as an equality of subgroup schemes -/

section Hodge

variable [IsAlgClosed k] [CharZero k] (G : CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G]

/-- Geometric points over the algebraically closed base. -/
abbrev geometricPoints (G : CommHopfAlgCat.{u} k) := Points G (CommAlgCat.of k k)

omit [IsAlgClosed k] in
private theorem reduced_coordinates : IsReduced G := by
  let : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k G)
  exact isReduced_of_smooth k G

/-- Cartier smoothness permits the passage from conjugation on geometric
points to scheme-theoretic normality in characteristic zero. -/
theorem normal_of_geometric_points (I : HopfIdeal k G)
    (hn : (quotientPointsSubgroup G I (CommAlgCat.of k k)).Normal) : I.IsNormal := by
  let : IsReduced G := reduced_coordinates G
  let : IsReduced (G ⧸ I.toIdeal) := reduced_coordinates (quotient G I)
  apply HopfIdeal.isNormal_of_forall_le_conjugate
  intro g x hx
  rw [HopfIdeal.mem_conjugate]
  apply HopfIdeal.mem_toIdeal.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
  intro φ
  let y : WithConv (G →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I.toIdeal))
  have hy : y ∈ quotientPointsSubgroup G I (CommAlgCat.of k k) :=
    quotientPointsHom_mem_quotientPointsSubgroup G I (CommAlgCat.of k k) (WithConv.toConv φ)
  have hz := (mem_quotientPointsSubgroup_iff G I (CommAlgCat.of k k) _).mp
    (hn.conj_mem y hy g) x hx
  have he := HopfAlgebra.comp_pointConjugationAlgHom g y
  rw [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at he
  rw [map_zero]
  exact (congrArg (fun t : WithConv (G →ₐ[k] k) => t.ofConv x) he).trans hz

variable {ι : Type*} (V : ι → Type u) [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] [∀ i, Comodule k G (V i)]

/-- The pointwise stabilizer of the Hodge tensors is normal if their
spaces are invariant. Each tensor word can have its own comodule. -/
theorem lemma_6_1_normalizes (I : HopfIdeal k G)
    (W : ∀ i, Submodule k (V i))
    (stab : ∀ x : geometricPoints G, x ∈ quotientPointsSubgroup G I (CommAlgCat.of k k) ↔
      ∀ i, ∀ v ∈ W i, Comodule.basePointsRepresentation (H := G) (V i) x v = v)
    (stable : ∀ (g : geometricPoints G) i, ∀ v ∈ W i,
      Comodule.basePointsRepresentation (H := G) (V i) g v ∈ W i) :
    I.IsNormal := by
  apply normal_of_geometric_points G I
  constructor
  intro n hn g
  apply (stab _).mpr
  intro i v hv
  let ρ := Comodule.basePointsRepresentation (R := k) (H := G) (V i)
  have h : ρ n (ρ g⁻¹ v) = ρ g⁻¹ v := (stab n).mp hn i _ (stable g⁻¹ i v hv)
  change ρ (g * n * g⁻¹) v = v
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The same group admits a single finite-dimensional regular subspace
description over *all* test algebras. This is a setwise stabilizer. -/
theorem hodge_stabilizer_finite_model (I : HopfIdeal k G) :
    ∃ U : Subcomodule k G G, Module.Finite k U.toSubmodule ∧
      ∀ (A : CommAlgCat.{u} k) (x : Points G A),
        x ∈ quotientPointsSubgroup G I A ↔
          ((I.definingSubspace U).baseChange A).map (Comodule.endOfPoint U x.ofConv) =
            (I.definingSubspace U).baseChange A := by
  let : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  exact I.exists_finite_subcomodule_stabilizer I.toIdeal.fg_of_isNoetherianRing

end Hodge

section Blocks

variable [CharZero k]

private theorem normal_sl2_dichotomy (N : Subgroup SL(2, k)) [hn : N.Normal] :
    N ≤ Subgroup.center SL(2, k) ∨ N = ⊤ := by
  have h : ∃ a : k, a ≠ 0 ∧ a ^ 2 ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  let : IsSimpleGroup PSL(2, k) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' h
  let Z := Subgroup.center SL(2, k)
  let q := QuotientGroup.mk' Z
  let : (N.map q).Normal := hn.map q (QuotientGroup.mk'_surjective Z)
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.map q) with hb | ht
  · left
    have := (Subgroup.map_eq_bot_iff N).mp hb
    rwa [show q.ker = Z from QuotientGroup.ker_mk' Z] at this
  · right
    have hs := congrArg (Subgroup.comap q) ht
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, show q.ker = Z from
      QuotientGroup.ker_mk' Z] at hs
    obtain ⟨a, ha, hasq⟩ := h
    have hle := hn.commutator_le_of_self_sup_commutative_eq_top hs
    rw [Matrix.SL2.commutator_eq_top ha hasq] at hle
    exact eq_top_iff.mpr hle

/-- A normal subgroup acting noncentrally on a normal copy of SL₂ contains
that copy. Simplicity of PSL₂ alone would leave a central ambiguity.
Perfectness and the three subgroups lemma remove it. -/
theorem contains_sl2_block {G : Type*} [Group G] (M : Subgroup G) [M.Normal]
    (e : SL(2, k) →* G) [e.range.Normal]
    (h : ⁅e.range, M⁆ ≠ ⊥) : e.range ≤ M := by
  rcases normal_sl2_dichotomy (M.comap e) with hc | ht
  · exfalso
    have hcentral : ⁅e.range, M⁆ ≤ Subgroup.centralizer (e.range : Set G) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Subgroup.commutator_le_left e.range M hx
      have ha := hc (show a ∈ M.comap e from Subgroup.commutator_le_right e.range M hx)
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨b, rfl⟩
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp ha b]
    have h₁ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hcentral
    have h₂ : ⁅⁅M, e.range⁆, e.range⁆ = ⊥ := by
      rw [Subgroup.commutator_comm M e.range]
      exact h₁
    have h₃ := Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂
    have hperfect : ⁅e.range, e.range⁆ = e.range := by
      have he := congrArg (Subgroup.map e)
        (Matrix.SL2.commutator_eq_top (a := (2 : k)) (by norm_num) (by norm_num))
      rwa [commutator_def, Subgroup.map_commutator, Subgroup.map_top] at he
    exact h (hperfect ▸ h₃)
  · rintro _ ⟨a, rfl⟩
    exact show a ∈ M.comap e by rw [ht]; trivial

end Blocks

/-! ## Theorem 6.2. Recover the ambient group -/

section Generation

variable [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
private theorem tate_surjective {G : Type*} [Group G] (s : G →* kˣ)
    (M : Subgroup G) (μ : kˣ →* G) (d : ℕ) (hd : 0 < d)
    (hμ : ∀ z, μ z ∈ M) (hs : ∀ z, s (μ z) = z ^ d) :
    ∀ y : kˣ, ∃ x ∈ M, s x = y := by
  intro y
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y : k) hd
  have hne : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at ha
    exact y.ne_zero ha.symm
  let z : kˣ := Units.mk0 a hne
  exact ⟨μ z, hμ z, (hs z).trans (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha))⟩

/-- Theorem 6.2, generation step. The input identifies the Tate kernel by
its normal special-linear blocks. Noncentrality is stated by a nontrivial
commutator, without assuming any block lies in the subgroup. The power on
the Tate cocharacter can be any positive integer. -/
theorem thm_6_2_mumford_tate_eq_group
    (G : CommHopfAlgCat.{u} k) [Algebra.FiniteType k G] (I : HopfIdeal k G)
    (hn : I.IsNormal) {ι : Type*}
    (block : ι → SL(2, k) →* geometricPoints G)
    (hnormal : ∀ i, (block i).range.Normal)
    (noncentral : ∀ i, ⁅(block i).range, quotientPointsSubgroup G I (CommAlgCat.of k k)⁆ ≠ ⊥)
    (s : geometricPoints G →* kˣ) (hker : s.ker ≤ ⨆ i, (block i).range)
    (μ : kˣ →* geometricPoints G) (d : ℕ) (hd : 0 < d)
    (hμ : ∀ z, μ z ∈ quotientPointsSubgroup G I (CommAlgCat.of k k))
    (hs : ∀ z, s (μ z) = z ^ d) :
    I = ⊥ ∧ ∀ A : CommAlgCat.{u} k, quotientPointsSubgroup G I A = ⊤ := by
  let M := quotientPointsSubgroup G I (CommAlgCat.of k k)
  let : M.Normal := quotientPointsSubgroup_normal G I hn _
  have hk : s.ker ≤ M := by
    refine hker.trans (iSup_le fun i => ?_)
    let : (block i).range.Normal := hnormal i
    exact contains_sl2_block M (block i) (noncentral i)
  have hall : ∀ x : geometricPoints G, x ∈ M := by
    intro x
    obtain ⟨y, hy, he⟩ := tate_surjective s M μ d hd hμ hs (s x)
    have hxy : x * y⁻¹ ∈ s.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    simpa using M.mul_mem (hk hxy) hy
  have hi : I = ⊥ := by
    let : IsReduced G := reduced_coordinates G
    refine eq_bot_iff.mpr ?_
    intro x hx
    apply HopfIdeal.mem_bot.mpr
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
    intro φ
    rw [map_zero]
    exact (mem_quotientPointsSubgroup_iff G I _ _).mp (hall (WithConv.toConv φ)) x hx
  exact ⟨hi, fun A => by rw [hi, quotientPointsSubgroup_bot]⟩

end Generation

end NonPeriodsDeep

end

end
