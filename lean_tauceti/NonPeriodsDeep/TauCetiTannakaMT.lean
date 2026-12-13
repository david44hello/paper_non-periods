-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriodsDeep.TauCetiBettiOrbit
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.Geometry.Hodge.TensorProduct.Basic
public import TauCeti.Geometry.Hodge.Dual
public import TauCeti.Geometry.Hodge.BaseChange
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Geometry.Hodge.Prod
public import TauCeti.Geometry.Hodge.Substructure

/-!
# The rational Hodge tensor stabilizer and Tannakian reconstruction

We work inside a rational affine group acting on a family of pure Betti
spaces. For the full linear ambient group this gives the pointwise
Hodge-tensor definition of the Mumford–Tate group. In a smaller ambient
group it gives the intersection with that group. The distinction matters
when applying the construction to monodromy.

The lines used below are in the direct sum of a tensor word with the
tensor unit. The first coordinate pins down the multiplier on each line.
All stabilizer statements are functorial in the value algebra, including
algebras with nilpotents.

For a finite direct sum, use `Family.generators` with `lemma_6_1_ambient`
and `thm_6_2_ambient`. The hypotheses on comparison orbits, geometric
containment, the block presentation and the action on the generators
are explicit. Local identification over an extension is an input to
`thm_6_2_local`.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep.MumfordTate

open TauCeti TauCeti.Hodge TauCeti.CommHopfAlgCat TensorProduct CategoryTheory
open scoped TensorProduct MatrixGroups

variable {H : CommHopfAlgCat.{0} ℚ}

/-- A pure rational Hodge structure with a rational action of the ambient
group. We impose no invariance of the filtration under this action. -/
structure Betti (H : CommHopfAlgCat.{0} ℚ) where
  V : Type
  [add : AddCommGroup V]
  [modQ : Module ℚ V]
  [finite : Module.Finite ℚ V]
  [action : Comodule ℚ H V]
  weight : ℤ
  hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) weight

attribute [instance] Betti.add Betti.modQ Betti.finite Betti.action

namespace Betti

variable (X Y : Betti H)

/-- Transport a lattice Hodge structure to its rational Betti coordinates. -/
abbrev ofLattice {L V W : Type} [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] [Comodule ℚ H V] [AddCommGroup W] [Module ℂ W]
    {i : L →ₗ[ℤ] V} {j : L →ₗ[ℤ] W} (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℂ j) {n : ℤ} (hs : HodgeStructure hj n) : Betti H where
  V := V
  weight := n
  hs := HodgeStructureOn.comap (rationalToComplexLinearEquiv hi hj) (by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      rw [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
        latticeConjugation_toEquiv_apply, latticeConj_rationalToComplexLinearEquiv_tmul]) hs

theorem tensor_conj (x : ℂ ⊗[ℚ] (X.V ⊗[ℚ] Y.V)) :
    AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ (X.V ⊗[ℚ] Y.V))).toEquiv x) =
      ((latticeConjugation (isBaseChange_ratTensorMap ℂ X.V)).tensorProduct
        (latticeConjugation (isBaseChange_ratTensorMap ℂ Y.V))).toEquiv
          (AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul v w =>
      simp only [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
        AlgebraTensorModule.distribBaseChange_tmul, Conjugation.tensorProduct_toEquiv_tmul,
        map_one]

/-- The diagonal coaction and TauCeti tensor Hodge structure on the same rational tensor. -/
abbrev tensor : Betti H where
  V := X.V ⊗[ℚ] Y.V
  action := Comodule.tensor ℚ H X.V Y.V
  weight := X.weight + Y.weight
  hs := HodgeStructureOn.comap (AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V)
    (tensor_conj X Y) (HodgeStructureOn.tensorProduct X.hs Y.hs)

theorem dual_conj (x : ℂ ⊗[ℚ] Module.Dual ℚ X.V) :
    TauCeti.Module.Dual.baseChangeEvaluationEquiv
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ (Module.Dual ℚ X.V))).toEquiv x) =
      (latticeConjugation (isBaseChange_ratTensorMap ℂ X.V)).dual.toEquiv
        (TauCeti.Module.Dual.baseChangeEvaluationEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b v =>
      simp [Conjugation.dual_toEquiv_apply, latticeConjugation_toEquiv_apply,
        TauCeti.Module.Dual.baseChangeEvaluation_tmul]

/-- The contragredient and TauCeti dual Hodge structure. -/
abbrev dual : Betti H where
  V := Module.Dual ℚ X.V
  action := Comodule.dual ℚ H X.V
  weight := -X.weight
  hs := HodgeStructureOn.comap TauCeti.Module.Dual.baseChangeEvaluationEquiv
    (dual_conj X) (HodgeStructureOn.dual X.hs)

/-- The tensor unit with trivial action and the Tate structure of weight zero. -/
abbrev unit (H : CommHopfAlgCat.{0} ℚ) : Betti H :=
  letI : Comodule ℚ H ℚ := Comodule.trivial
  ofLattice (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0)

/-- In weight zero the rational vectors in filtration zero are precisely
the rational vectors in the (0,0) component. -/
theorem hodge_iff (hw : X.weight = 0) (v : X.V) :
    v ∈ rationalPart (X.hs.F 0) ↔ 1 ⊗ₜ[ℚ] v ∈ X.hs.piece 0 := by
  have hfix : (latticeConjugation (isBaseChange_ratTensorMap ℂ X.V)).toEquiv
      (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
    rw [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul, map_one]
  rw [X.hs.mem_piece_iff_of_conj_eq 0 hfix, show X.weight - 0 = 0 by rw [sub_zero, hw], and_self]
  rfl

theorem piece_zero (hw : X.weight = 0) :
    X.hs.piece 0 = X.hs.F 0 ⊓ X.hs.conjF 0 := by
  rw [X.hs.piece_def, show X.weight - 0 = 0 by rw [sub_zero, hw]]

end Betti

/-- Tensor expressions in the pure summands of the given family. -/
inductive Word (ι : Type*) where
  | unit
  | gen (i : ι)
  | tensor (x y : Word ι)
  | dual (x : Word ι)

variable {ι : Type*} (B : ι → Betti H)

/-- Both the Hodge structure and the comodule are built recursively. -/
def realize : Word ι → Betti H
  | .unit => Betti.unit H
  | .gen i => B i
  | .tensor x y => (realize x).tensor (realize y)
  | .dual x => (realize x).dual

namespace Word

/-- Right-associated tensor powers, including the unit at exponent zero. -/
def power (x : Word ι) : ℕ → Word ι
  | 0 => .unit
  | n + 1 => .tensor x (power x n)

/-- The word for the a-th tensor power times the b-th dual tensor power. -/
def mixed (i : ι) (a b : ℕ) : Word ι :=
  .tensor ((gen i).power a) ((dual (gen i)).power b)

theorem power_weight (x : Word ι) (a : ℕ) :
    (realize B (x.power a)).weight = a * (realize B x).weight := by
  induction a with
  | zero => change -2 * (0 : ℤ) = _; simp
  | succ n ih =>
    change (realize B x).weight + (realize B (x.power n)).weight = _
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem mixed_weight (i : ι) (a b : ℕ) :
    (realize B (mixed i a b)).weight = ((a : ℤ) - b) * (B i).weight := by
  change (realize B ((gen i).power a)).weight +
    (realize B ((dual (gen i)).power b)).weight = _
  rw [power_weight, power_weight, sub_mul, sub_eq_add_neg, ← mul_neg]
  rfl

end Word

/-- Exactly the words to which the weight-zero Hodge criterion applies. -/
abbrev ZeroWord := {w : Word ι // (realize B w).weight = 0}

abbrev space (w : ZeroWord B) := (realize B w.val).V

def filtration (w : ZeroWord B) : Submodule ℂ (ℂ ⊗[ℚ] space B w) :=
  (realize B w.val).hs.F 0

/-- Only rational classes, before extension of scalars. -/
def classes (w : ZeroWord B) : Submodule ℚ (space B w) :=
  rationalPart ((realize B w.val).hs.piece 0)

theorem mem_classes (w : ZeroWord B) (v : space B w) :
    v ∈ classes B w ↔ v ∈ rationalPart (filtration B w) :=
  ((realize B w.val).hodge_iff w.property v).symm

section Lines

variable {V : Type} [AddCommGroup V] [Module ℚ V] [Comodule ℚ H V]

local instance unitAction : Comodule ℚ H ℚ := Comodule.trivial
attribute [local instance] Comodule.Prod

/-- A normalized line in the direct sum with the tensor unit. -/
def graphLine (v : V) : Submodule ℚ (ℚ × V) :=
  Submodule.span ℚ {(1, v)}

variable (A : CommAlgCat.{0} ℚ) (g : WithConv (H →ₐ[ℚ] A))

/-- Stabilizing the normalized line over any value algebra is equivalent
to fixing the tensor itself. Projection onto the unit forces multiplier one. -/
theorem graphLine_iff (v : V) :
    ((graphLine v).baseChange A).map (Comodule.endOfPoint (ℚ × V) g.ofConv) =
        (graphLine v).baseChange A ↔
      Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  rw [graphLine, Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
    Submodule.map_span, Set.image_singleton]
  constructor
  · intro h
    have hmem := h.le (Submodule.mem_span_singleton_self _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hfst := congrArg ((LinearMap.fst ℚ ℚ V).baseChange A) ha
    have h₁ := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodFst (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodFst_toLinearMap, Comodule.endOfPoint_trivial] at h₁
    rw [map_smul, ← LinearMap.comp_apply, h₁, LinearMap.id_comp,
      LinearMap.baseChange_tmul, LinearMap.fst_apply] at hfst
    have ha1 : a = 1 := by
      simpa using congrArg (AlgebraTensorModule.rid ℚ A A) hfst
    rw [ha1, one_smul] at ha
    have h₂ := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodSnd (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodSnd_toLinearMap] at h₂
    have hsnd := congrArg ((LinearMap.snd ℚ ℚ V).baseChange A) ha.symm
    rw [← LinearMap.comp_apply, h₂, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearMap.snd_apply] at hsnd
    exact hsnd
  · intro hv
    have hl := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodInl (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    have hr := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodInr (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodInl_toLinearMap, Comodule.endOfPoint_trivial] at hl
    rw [Comodule.prodInr_toLinearMap] at hr
    have hl' := LinearMap.congr_fun hl ((1 : A) ⊗ₜ[ℚ] (1 : ℚ))
    have hr' := LinearMap.congr_fun hr ((1 : A) ⊗ₜ[ℚ] v)
    simp only [LinearMap.comp_apply, hv, LinearMap.id_apply, LinearMap.baseChange_tmul,
      LinearMap.inl_apply, LinearMap.inr_apply] at hl' hr'
    have he := congrArg₂ (· + ·) hl' hr'
    rw [← map_add, ← tmul_add, Prod.mk_add_mk, add_zero, zero_add] at he
    rw [← he]

/-- The rational Hopf ideal of the pointwise stabilizer of one tensor. -/
def vectorIdeal (H : CommHopfAlgCat.{0} ℚ) [Comodule ℚ H V] (v : V) : HopfIdeal ℚ H :=
  (graphLine v).stabilizerHopfIdeal H

theorem vectorIdeal_iff (v : V) :
    (vectorIdeal H v).toIdeal ≤ RingHom.ker g.ofConv ↔
      Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v :=
  ((graphLine v).stabilizerHopfIdeal_le_ker_iff g).trans (graphLine_iff A g v)

end Lines

section HodgeLines

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Scalar extension of a graph line, written in the product coordinates. -/
def splitMap (V : Type) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] (ℚ × V) →ₗ[ℂ] ℂ × (ℂ ⊗[ℚ] V) :=
  ((AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap ∘ₗ (LinearMap.fst ℚ ℚ V).baseChange ℂ).prod
    ((LinearMap.snd ℚ ℚ V).baseChange ℂ)

theorem graphLine_complex (v : V) :
    ((graphLine v).baseChange ℂ).map (splitMap V) =
      Submodule.span ℂ {((1 : ℂ), (1 : ℂ) ⊗ₜ[ℚ] v)} := by
  rw [graphLine, Submodule.baseChange_span, Set.image_singleton, Submodule.map_span,
    Set.image_singleton]
  simp [splitMap]

/-- The direct sum with the Tate unit at weight zero. -/
def withUnit (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) 0) :=
  HodgeStructureOn.prod (tate 0) hs
    (latticeConjugation_prodMap_toEquiv_apply isBaseChange_tateLatticeMap
      (isBaseChange_ratTensorMap ℂ V))

/-- A rational graph line is a sub-Hodge structure exactly when its
second coordinate has type (0,0). Indeed its intersections with all
other pieces vanish by projection to the Tate unit. -/
theorem graphLine_hodge_iff (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) 0) (v : V) :
    (withUnit hs).IsSubstructure (((graphLine v).baseChange ℂ).map (splitMap V)) ↔
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ hs.piece 0 := by
  rw [graphLine_complex]
  let t : ℂ × (ℂ ⊗[ℚ] V) := (1, (1 : ℂ) ⊗ₜ[ℚ] v)
  let L := Submodule.span ℂ {t}
  have ht : t ∈ L := Submodule.mem_span_singleton_self _
  have piece (p : ℤ) : (withUnit hs).piece p = ((tate 0).piece p).prod (hs.piece p) :=
    HodgeStructureOn.prod_piece _ _ _ _
  constructor
  · intro h
    have hle : L ≤ (withUnit hs).piece 0 := by
      refine h.le_iSup_inf_piece.trans (iSup_le fun p => ?_)
      by_cases hp : p = 0
      · subst p
        exact inf_le_right
      rintro x ⟨hx, hx'⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [piece, tate_piece, neg_zero, ite_eq_right hp] at hx'
      have ha : a = 0 := by simpa [t] using (Submodule.mem_prod.mp hx').1
      rw [ha, zero_smul]
      exact Submodule.zero_mem _
    have h₀ := hle ht
    rw [piece] at h₀
    exact (Submodule.mem_prod.mp h₀).2
  · intro h
    constructor
    · intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(starRingEnd ℂ) a, ?_⟩
      rw [map_smulₛₗ, latticeConjugation_prodMap_toEquiv_apply
        isBaseChange_tateLatticeMap (isBaseChange_ratTensorMap ℂ V)]
      simp [latticeConjugation_toEquiv_apply, latticeConj_tateLatticeMap]
    · apply le_iSup_of_le (0 : ℤ)
      apply le_inf le_rfl
      rw [Submodule.span_singleton_le_iff_mem, piece, tate_piece, neg_zero, ite_eq_left rfl]
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, h⟩

end HodgeLines

/-- Read the weight-zero structure with its weight index specialized. -/
def zeroHS (w : ZeroWord B) : HodgeStructure (isBaseChange_ratTensorMap ℂ (space B w)) 0 :=
  Eq.rec (motive := fun n _ => HodgeStructure (isBaseChange_ratTensorMap ℂ (space B w)) n)
    (realize B w.val).hs w.property

theorem zeroHS_piece (w : ZeroWord B) :
    (zeroHS B w).piece 0 = (realize B w.val).hs.piece 0 := by
  suffices aux : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℤ)
      (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) n) (h : n = 0),
      (Eq.rec (motive := fun n _ => HodgeStructure (isBaseChange_ratTensorMap ℂ V) n)
        hs h).piece 0 = hs.piece 0 from aux (space B w) _ (realize B w.val).hs w.property
  intro V _ _ n hs h
  subst n
  rfl

theorem isHodgeLine_iff (w : ZeroWord B) (v : space B w) :
    (withUnit (zeroHS B w)).IsSubstructure
      (((graphLine v).baseChange ℂ).map (splitMap (space B w))) ↔ v ∈ classes B w := by
  rw [graphLine_hodge_iff, zeroHS_piece]
  rfl

/-- The sum of the defining ideals cuts out the intersection of all
stabilizers, including those from arbitrarily high tensor powers. -/
def ideal : HopfIdeal ℚ H :=
  ⨆ w : ZeroWord B, ⨆ v : classes B w, vectorIdeal H v.val

/-- The coordinate algebra of the common stabilizer inside the given group. -/
abbrev coordinate := quotient H (ideal B)

/-- The affine group scheme over the rationals represented by this quotient. -/
def scheme : AffineGroupSchemeCat (CommRingCat.of ℚ) :=
  (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of ℚ)).functor.obj
    (Opposite.op (coordinate B))

/-- The inclusion is a closed immersion on Hopf spectra. -/
theorem closed_immersion :
    AlgebraicGeometry.IsClosedImmersion
      (((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map
        (mkQuotient H (ideal B)).op).hom.hom.left) :=
  (isClosedImmersion_hopfSpec_map_iff (S := CommRingCat.of ℚ) _).mpr
    (mkQuotient_surjective H (ideal B))

/-- Reconstructing from finite representations of the quotient recovers
the entire stabilizer functor, naturally in the value algebra. -/
def reconstruction :
    quotientPointsSubgroupFunctor H (ideal B) ⋙ GrpCat.uliftFunctor.{1, 0} ≅
      Tannaka.tensorAutFunctor ℚ (coordinate B) :=
  Functor.isoWhiskerRight (quotientPointsSubgroupNatIso H (ideal B)).symm _ ≪≫
    Tannaka.pointsFunctorIsoTensorAutFunctor ℚ (coordinate B)

section Points

attribute [local instance] unitAction Comodule.Prod

variable (A : CommAlgCat.{0} ℚ)

/-- The stabilizer is characterized on all algebras by the action on
rational Hodge classes. No stabilizer hypothesis is needed. -/
theorem mem_iff (g : WithConv (H →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup H (ideal B) A ↔
      ∀ w : ZeroWord B, ∀ v ∈ classes B w,
        Comodule.endOfPoint (space B w) g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  rw [mem_quotientPointsSubgroup_iff]
  change (ideal B).toIdeal ≤ RingHom.ker g.ofConv ↔ _
  simp only [ideal, HopfIdeal.iSup_toIdeal, iSup_le_iff, vectorIdeal_iff A g,
    Subtype.forall]

theorem mem_filtration_iff (g : WithConv (H →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup H (ideal B) A ↔
      ∀ w : ZeroWord B, ∀ v ∈ rationalPart (filtration B w),
        Comodule.endOfPoint (space B w) g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  rw [mem_iff B A g]
  simp only [mem_classes]

/-- The equivalent line criterion, in the direct sums with the unit. -/
theorem mem_lines_iff (g : WithConv (H →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup H (ideal B) A ↔
      ∀ w : ZeroWord B, ∀ v ∈ classes B w,
        ((graphLine v).baseChange A).map
          (Comodule.endOfPoint (ℚ × space B w) g.ofConv) = (graphLine v).baseChange A := by
  rw [mem_iff B A g]
  simp only [graphLine_iff A g]

/-- Tensor automorphisms of the ambient fibre functor whose reconstructed
point factors through the stabilizer. -/
def tensorAutSubgroup :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ H A)) :=
  (quotientPointsSubgroup H (ideal B) A).comap
    (Tannaka.fgPointTensorIsoEquiv ℚ H A).symm.toMonoidHom

/-- The quotient's own tensor automorphism group is isomorphic to the
subgroup of ambient tensor automorphisms fixing the Hodge classes. -/
def tensorAutEquiv :
    Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ (coordinate B) A) ≃*
      tensorAutSubgroup B A :=
  let e := Tannaka.fgPointTensorIsoEquiv ℚ H A
  let U := quotientPointsSubgroup H (ideal B) A
  let q := MonoidHom.ofInjective (f := (quotientPointsHom H (ideal B) A).hom)
    (quotientPointsHom_injective H (ideal B) A)
  (Tannaka.fgPointTensorIsoEquiv ℚ (coordinate B) A).symm.trans
    (q.trans ((e.subgroupMap U).trans (MulEquiv.subgroupCongr
      (Subgroup.map_equiv_eq_comap_symm' e U))))

/-- Reconstruction commutes with the inclusion on points. -/
theorem tensorAutEquiv_point
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ (coordinate B) A)) :
    Tannaka.reconstructedPoint ℚ H A (tensorAutEquiv B A η).val =
      quotientPointsHom H (ideal B) A (Tannaka.reconstructedPoint ℚ (coordinate B) A η) := by
  rw [← Tannaka.fgPointTensorIsoEquiv_symm_apply, ← Tannaka.fgPointTensorIsoEquiv_symm_apply]
  exact (Tannaka.fgPointTensorIsoEquiv ℚ H A).symm_apply_apply _

/-- Componentwise form of the condition on tensor automorphisms. -/
theorem mem_tensorAut_iff (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ H A)) :
    η ∈ tensorAutSubgroup B A ↔
      ∀ w : ZeroWord B, ∀ v ∈ classes B w,
        Tannaka.scalarExtensionComponent ℚ H A η (FGComoduleCat.of (space B w))
          (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  rw [tensorAutSubgroup, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    Tannaka.fgPointTensorIsoEquiv_symm_apply, mem_iff]
  simp only [← Tannaka.endOfPoint_reconstructedPoint]

/-- The same tensor automorphisms preserve the normalized Hodge lines,
and conversely. -/
theorem mem_tensorAut_lines_iff (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ H A)) :
    η ∈ tensorAutSubgroup B A ↔
      ∀ w : ZeroWord B, ∀ v ∈ classes B w,
        ((graphLine v).baseChange A).map
          (Tannaka.scalarExtensionComponent ℚ H A η (FGComoduleCat.of (ℚ × space B w))) =
            (graphLine v).baseChange A := by
  rw [tensorAutSubgroup, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    Tannaka.fgPointTensorIsoEquiv_symm_apply, mem_lines_iff]
  simp only [← Tannaka.endOfPoint_reconstructedPoint]

/-- Tannakian formulation using Hodge-stable lines in the unital direct sums. -/
theorem tensorAut_hodge_lines (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor ℚ H A)) :
    η ∈ tensorAutSubgroup B A ↔
      ∀ (w : ZeroWord B) (v : space B w),
        (withUnit (zeroHS B w)).IsSubstructure
          (((graphLine v).baseChange ℂ).map (splitMap (space B w))) →
        ((graphLine v).baseChange A).map
          (Tannaka.scalarExtensionComponent ℚ H A η (FGComoduleCat.of (ℚ × space B w))) =
            (graphLine v).baseChange A := by
  rw [mem_tensorAut_lines_iff]
  simp only [isHodgeLine_iff]

end Points

/-- For one pure structure in a rational basis the ambient object can
be the actual full GL, with its standard representation. -/
def standard {n : ℕ} {k : ℤ}
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ (Fin n → ℚ)) k) :
    Unit → Betti (GeneralLinear.coordinateHopfAlgebra ℚ n) :=
  fun _ =>
    { V := Fin n → ℚ
      action := GeneralLinear.standardComodule ℚ n
      weight := k
      hs := hs }

/-- The absolute pointwise Hodge-tensor group of a pure Hodge structure. -/
def mumfordTate {n : ℕ} {k : ℤ}
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ (Fin n → ℚ)) k) :
    AffineGroupSchemeCat (CommRingCat.of ℚ) :=
  scheme (standard hs)

section Cocharacter

variable (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ))

/-- A cocharacter acts in degree p by the p-th power. This test will
only be required on the generating summands. -/
def HasHodgeAction (X : Betti H) : Prop :=
  ∀ (z : ℂˣ) (p : ℤ) (x : ℂ ⊗[ℚ] X.V), x ∈ X.hs.piece p →
    Comodule.endOfPoint X.V (μ z).ofConv x = (z.val ^ p) • x

theorem unit_action : HasHodgeAction μ (Betti.unit H) := by
  intro z p x hx
  by_cases hp : p = 0
  · subst p
    rw [zpow_zero, one_smul]
    exact LinearMap.congr_fun (Comodule.endOfPoint_trivial (V := ℚ) (μ z).ofConv) x
  · have hb : (Betti.unit H).hs.piece p = ⊥ := by
      dsimp only [Betti.unit, Betti.ofLattice]
      rw [HodgeStructureOn.comap_piece, tate_piece, neg_zero, ite_eq_right hp]
      exact (Submodule.comap_bot _).trans (LinearEquiv.ker _)
    rw [hb, Submodule.mem_bot] at hx
    rw [hx, map_zero, smul_zero]

variable {μ} {X Y : Betti H}

theorem HasHodgeAction.tensor (hx : HasHodgeAction μ X) (hy : HasHodgeAction μ Y) :
    HasHodgeAction μ (X.tensor Y) := by
  intro z p t ht
  let e := AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V
  let _ := Comodule.tensor ℚ H X.V Y.V
  let f := Comodule.endOfPoint (X.V ⊗[ℚ] Y.V) (μ z).ofConv
  have hle : (HodgeStructureOn.tensorProduct X.hs Y.hs).piece p ≤
      LinearMap.ker ((f ∘ₗ e.symm.toLinearMap) - (z.val ^ p) • e.symm.toLinearMap) := by
    rw [HodgeStructureOn.tensorProduct_piece_eq_iSup]
    apply iSup_le
    intro r
    rw [Submodule.map₂_le]
    intro x hx' y hy'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.smul_apply, TensorProduct.mk_apply]
    have ha := LinearMap.congr_fun
      (Comodule.endOfPoint_tensor (V := X.V) (W := Y.V) (μ z).ofConv) (x ⊗ₜ[ℂ] y)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hx z r x hx',
      hy z (p - r) y hy', smul_tmul, tmul_smul, map_smul, smul_smul] at ha
    rw [← zpow_add₀ z.ne_zero, sub_add_cancel] at ha
    exact ha.symm
  have ht' : e t ∈ (HodgeStructureOn.tensorProduct X.hs Y.hs).piece p := by
    dsimp only [Betti.tensor] at ht
    rw [HodgeStructureOn.comap_piece] at ht
    exact ht
  have he := hle ht'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
  exact he

theorem HasHodgeAction.dual (hx : HasHodgeAction μ X) :
    HasHodgeAction μ X.dual := by
  intro z p t ht
  let e := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := ℚ) (A := ℂ) (M := X.V)
  have ht' : e t ∈ (HodgeStructureOn.dual X.hs).piece p := by
    dsimp only [Betti.dual] at ht
    rw [HodgeStructureOn.comap_piece] at ht
    exact ht
  apply e.injective
  rw [map_smul]
  apply LinearMap.ext
  intro u
  induction u using X.hs.piece_induction_on with
  | zero => simp
  | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  | mem q x hq =>
    have h := Comodule.baseChangeEvaluation_dual_endOfPoint (μ z) t x
    rw [← map_inv, hx z⁻¹ q x hq, map_smul] at h
    rw [LinearMap.smul_apply]
    simp only [e, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply]
    refine h.trans ?_
    by_cases hqp : q = -p
    · rw [hqp, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg, inv_inv]
    · have hz := X.hs.apply_eq_zero_of_mem_piece_of_ne hq ht' hqp
      simp only [e, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply] at hz
      rw [hz, smul_zero, smul_zero]

variable (μ)

theorem word_action (ha : ∀ i, HasHodgeAction μ (B i)) (w : Word ι) :
    HasHodgeAction μ (realize B w) := by
  induction w with
  | unit => exact unit_action μ
  | gen i => exact ha i
  | tensor x y hx hy => exact hx.tensor hy
  | dual x hx => exact hx.dual

/-- The Hodge cocharacter fixes rational Hodge tensors in every word. -/
theorem cocharacter_mem (ha : ∀ i, HasHodgeAction μ (B i)) (z : ℂˣ) :
    μ z ∈ quotientPointsSubgroup H (ideal B) (CommAlgCat.of ℚ ℂ) := by
  apply (mem_iff B _ _).mpr
  intro w v hv
  have he := word_action B μ ha w.val z 0 (1 ⊗ₜ[ℚ] v) hv
  rw [zpow_zero, one_smul] at he
  exact he

end Cocharacter

/-- The filtration consequence of the comparison-orbit theorem in Betti
coordinates. Only rational (0,0) classes are tested. -/
def OrbitCondition : Prop :=
  ∀ (g : H →ₐ[ℚ] ℂ) (w : ZeroWord B), ∀ v ∈ classes B w,
    Comodule.endOfPoint (space B w) g (1 ⊗ₜ[ℚ] v) ∈ filtration B w

theorem OrbitCondition.filtration_test (ho : OrbitCondition B) :
    ∀ (g : H →ₐ[ℚ] ℂ) (w : ZeroWord B), ∀ v ∈ rationalPart (filtration B w),
      Comodule.endOfPoint (space B w) g (1 ⊗ₜ[ℚ] v) ∈ filtration B w :=
  fun g w v hv => ho g w v ((mem_classes B w v).mpr hv)

/-- Normality of the common Hodge stabilizer inside the acting group. -/
theorem lemma_6_1 [Algebra.FiniteType ℚ H] (ho : OrbitCondition B) :
    (ideal B).IsNormal :=
  lemma_6_1_normal_of_filtration (ideal B) (space B) (filtration B)
    (mem_filtration_iff B (CommAlgCat.of ℚ ℂ)) (ho.filtration_test B)

/-- A block element carries a degree-zero vector to a nonzero vector of
strictly positive Hodge degree. No commutator condition is assumed. -/
def CrossesDegrees (block : SL(2, ℂ) →* WithConv (H →ₐ[ℚ] ℂ)) : Prop :=
  ∃ (i : ι) (d : ℕ) (x : ℂ ⊗[ℚ] (B i).V) (a : SL(2, ℂ)),
    d ≠ 0 ∧ x ∈ (B i).hs.piece 0 ∧
    Comodule.endOfPoint (B i).V (block a).ofConv x ≠ 0 ∧
    Comodule.endOfPoint (B i).V (block a).ofConv x ∈ (B i).hs.piece d

/-- The two Hodge characters distinguish a block element from its conjugate. -/
theorem not_commuting (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ))
    (ha : ∀ i, HasHodgeAction μ (B i))
    (block : SL(2, ℂ) →* WithConv (H →ₐ[ℚ] ℂ)) (hc : CrossesDegrees B block) :
    ∃ (z : ℂˣ) (a : SL(2, ℂ)), μ z * block a ≠ block a * μ z := by
  obtain ⟨i, d, x, a, hd, hx, hy, hy'⟩ := hc
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  refine ⟨z, a, ?_⟩
  intro hcomm
  have h := congrArg (fun g : WithConv (H →ₐ[ℚ] ℂ) =>
    Comodule.endOfPoint (B i).V g.ofConv x) hcomm
  rw [Comodule.endOfPoint_convMul, Comodule.endOfPoint_convMul,
    LinearMap.comp_apply, LinearMap.comp_apply, ha i z _ _ hy', ha i z _ _ hx,
    zpow_zero, one_smul, zpow_natCast] at h
  have hpow : (2 : ℂ) ^ d = 1 := smul_left_injective ℂ hy (h.trans (one_smul ℂ _).symm)
  have hnorm := congrArg norm hpow
  rw [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
  exact (one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) hd).ne' hnorm

theorem noncentral (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ))
    (ha : ∀ i, HasHodgeAction μ (B i))
    (block : SL(2, ℂ) →* WithConv (H →ₐ[ℚ] ℂ)) (hc : CrossesDegrees B block) :
    ⁅block.range, quotientPointsSubgroup H (ideal B) (CommAlgCat.of ℚ ℂ)⁆ ≠ ⊥ := by
  obtain ⟨z, a, h⟩ := not_commuting B μ ha block hc
  intro heq
  exact h (Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp heq (show block a ∈ block.range from
      ⟨a, rfl⟩)) (μ z) (cocharacter_mem B μ ha z))

/-- A nonzero Tate vector in degree one on which the group acts by s. -/
def TateCharacter (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ) : Prop :=
  ∃ (i : ι) (t : ℂ ⊗[ℚ] (B i).V), t ≠ 0 ∧ t ∈ (B i).hs.piece 1 ∧
    ∀ g, Comodule.endOfPoint (B i).V g.ofConv t = (s g).val • t

theorem tate_section (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ) (ht : TateCharacter B s)
    (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ)) (ha : ∀ i, HasHodgeAction μ (B i))
    (z : ℂˣ) : s (μ z) = z := by
  obtain ⟨i, t, hn, hp, h⟩ := ht
  apply Units.ext
  apply smul_left_injective ℂ hn
  simpa only [zpow_one] using (h (μ z)).symm.trans (ha i z 1 t hp)

/-- Theorem 6.2 inside the rationalized group. The inputs describe its
special-linear factors, comparison orbits and the Hodge action on the
generators. The cocharacter inclusion and noncentrality are consequences. -/
theorem thm_6_2 [Algebra.FiniteType ℚ H] (ho : OrbitCondition B)
    {r : ℕ} (block : Fin r → SL(2, ℂ) →* WithConv (H →ₐ[ℚ] ℂ))
    (hn : ∀ i, (block i).range.Normal) (hc : ∀ i, CrossesDegrees B (block i))
    (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ) (hk : s.ker ≤ ⨆ i, (block i).range)
    (ht : TateCharacter B s) (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ))
    (ha : ∀ i, HasHodgeAction μ (B i)) :
    ideal B = ⊥ ∧ ∀ A : CommAlgCat.{0} ℚ, quotientPointsSubgroup H (ideal B) A = ⊤ :=
  thm_6_2_over_rat (ideal B) (space B) (filtration B)
    (mem_filtration_iff B (CommAlgCat.of ℚ ℂ)) (ho.filtration_test B)
    block hn (fun i => noncentral B μ ha (block i) (hc i)) s hk μ
    (cocharacter_mem B μ ha) (tate_section B s ht μ ha)

/-- Equality is through the canonical closed immersion. -/
theorem inclusion_isIso (h : ideal B = ⊥) :
    IsIso ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map
      (mkQuotient H (ideal B)).op) := by
  rw [h, ← quotientBotIso_inv]
  infer_instance

/-- Prime-by-prime consequence. A closed subgroup over K which becomes
the full group after algebraic extension L equals the base-changed Hodge
stabilizer once the rational equality has been established. -/
theorem equality_over_field (h : ideal B = ⊥) (K L : Type) [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L]
    (J : HopfIdeal K (baseChange (K := K) H))
    (hJ : baseChangeHopfIdeal (K := L) J = ⊥) :
    J = baseChangeHopfIdeal (K := K) (ideal B) := by
  apply baseChangeHopfIdeal_injective (K := L)
  rw [h, baseChangeHopfIdeal_bot, baseChangeHopfIdeal_bot, hJ]

section Ambient

/-!
The linear ambient group and the rationalized monodromy group can differ.
A morphism on coordinate rings restricts each tensor representation to
monodromy. For the normalizer statement no prior inclusion of the Hodge
group in monodromy is needed.
-/

variable {G : CommHopfAlgCat.{0} ℚ} (f : H ⟶ G)

/-- The comparison-orbit condition restricted to the smaller group. -/
def OrbitAlong : Prop :=
  ∀ (g : G →ₐ[ℚ] ℂ) (w : ZeroWord B), ∀ v ∈ classes B w,
    Comodule.endOfPoint (space B w) (g.comp f.hom.toAlgHom) (1 ⊗ₜ[ℚ] v) ∈ filtration B w

variable (A : CommAlgCat.{0} ℚ)

private theorem evaluate_in_span {V : Type} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (x : G ⊗[ℚ] V) (hx : x ∈ W.baseChange G) (g : G →ₐ[ℚ] A) :
    g.toLinearMap.rTensor V x ∈ W.baseChange A := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    rw [TensorProduct.mk_apply, LinearMap.rTensor_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ hv
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have he (y : G ⊗[ℚ] V) :
        g.toLinearMap.rTensor V (a • y) = g a • g.toLinearMap.rTensor V y := by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul b v => simp [TensorProduct.smul_tmul']
    rw [he]
    exact Submodule.smul_mem _ _ hx

private theorem orbit_evaluate {V : Type} [AddCommGroup V] [Module ℚ V] [Comodule ℚ G V]
    {K : Type} [CommRing K] [Algebra ℚ K] (g : G →ₐ[ℚ] K) (v : V) :
    Comodule.endOfPoint V g (1 ⊗ₜ[ℚ] v) = g.toLinearMap.rTensor V
      (TensorProduct.comm ℚ V G (Comodule.coact (R := ℚ) (C := G) v)) := by
  rw [Comodule.endOfPoint_tmul, one_smul]
  generalize Comodule.coact (R := ℚ) (C := G) v = x
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Descent from the complex orbit test works for every point, even
over a nonreduced value algebra. -/
theorem orbit_along_span [Algebra.FiniteType ℚ G] (ho : OrbitAlong B f)
    (g : G →ₐ[ℚ] A) (w : ZeroWord B) (v : space B w) (hv : v ∈ classes B w) :
    Comodule.endOfPoint (space B w) (g.comp f.hom.toAlgHom) (1 ⊗ₜ[ℚ] v) ∈
      (rationalPart (filtration B w)).baseChange A := by
  let _ : Comodule ℚ G (space B w) := Comodule.Corestrict f.hom.toCoalgHom
  rw [← Comodule.endOfPoint_corestrict f.hom, orbit_evaluate (G := G)]
  apply evaluate_in_span A
  apply tensor_rational_descent (H := G)
  intro u
  rw [← orbit_evaluate (G := G), Comodule.endOfPoint_corestrict]
  exact ho u w v hv

/-- Lemma 6.1 in an ambient linear group. All points of monodromy
normalize the full stabilizer, even before proving it lies in monodromy. -/
theorem lemma_6_1_ambient [Algebra.FiniteType ℚ G] (ho : OrbitAlong B f)
    (g : WithConv (G →ₐ[ℚ] A)) (m : WithConv (H →ₐ[ℚ] A))
    (hm : m ∈ quotientPointsSubgroup H (ideal B) A) :
    AlgHom.mapDomain f.hom g * m * (AlgHom.mapDomain f.hom g)⁻¹ ∈
      quotientPointsSubgroup H (ideal B) A := by
  apply (mem_iff B A _).mpr
  intro w v hv
  have fixed (y : A ⊗[ℚ] space B w) (hy : y ∈ (rationalPart (filtration B w)).baseChange A) :
      Comodule.endOfPoint (space B w) m.ofConv y = y := by
    rw [Submodule.baseChange_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact (mem_filtration_iff B A m).mp hm w u hu
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  have hinv : Comodule.endOfPoint (space B w) ((AlgHom.mapDomain f.hom g)⁻¹).ofConv
      (1 ⊗ₜ[ℚ] v) ∈ (rationalPart (filtration B w)).baseChange A := by
    rw [← map_inv]
    exact orbit_along_span B f A ho (g⁻¹).ofConv w v hv
  rw [Comodule.endOfPoint_convMul, Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    LinearMap.comp_apply, fixed _ hinv, ← LinearMap.comp_apply,
    ← Comodule.endOfPoint_convMul, mul_inv_cancel, Comodule.endOfPoint_convOne]
  rfl

/-- The intersection of the stabilizer with the group acting through f,
in the smaller group's own coordinates. -/
theorem restricted_mem_iff (g : WithConv (G →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup G ((ideal B).map f.hom) A ↔
      AlgHom.mapDomain f.hom g ∈ quotientPointsSubgroup H (ideal B) A :=
  mem_quotientPointsSubgroup_map_iff f (ideal B) A g

/-- Generation for the smaller group. This proves its inclusion in the
ambient Hodge stabilizer without assuming the reverse inclusion. -/
theorem thm_6_2_along [Algebra.FiniteType ℚ G] (ho : OrbitAlong B f)
    {r : ℕ} (block : Fin r → SL(2, ℂ) →* WithConv (G →ₐ[ℚ] ℂ))
    (hn : ∀ i, (block i).range.Normal)
    (hc : ∀ i, CrossesDegrees B ((AlgHom.mapDomain f.hom).comp (block i)))
    (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ)
    (hk : (s.comp (AlgHom.mapDomain f.hom)).ker ≤ ⨆ i, (block i).range)
    (ht : TateCharacter B s) (μ : ℂˣ →* WithConv (G →ₐ[ℚ] ℂ))
    (ha : ∀ i, HasHodgeAction ((AlgHom.mapDomain f.hom).comp μ) (B i)) :
    (ideal B).map f.hom = ⊥ := by
  let j := AlgHom.mapDomain (A := ℂ) f.hom
  let I := (ideal B).map f.hom
  have hμ (z : ℂˣ) : μ z ∈ quotientPointsSubgroup G I (CommAlgCat.of ℚ ℂ) :=
    (restricted_mem_iff B f _ _).mpr (cocharacter_mem B (j.comp μ) ha z)
  have hnc (i : Fin r) :
      ⁅(block i).range, quotientPointsSubgroup G I (CommAlgCat.of ℚ ℂ)⁆ ≠ ⊥ := by
    obtain ⟨z, a, h⟩ := not_commuting B (j.comp μ) ha (j.comp (block i)) (hc i)
    intro heq
    have hcomm := Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp heq
        (show block i a ∈ (block i).range from ⟨a, rfl⟩)) (μ z) (hμ z)
    exact h ((map_mul j _ _).symm.trans ((congrArg j hcomm).trans (map_mul j _ _)))
  let _ : ∀ w : ZeroWord B, Comodule ℚ G (space B w) :=
    fun _ => Comodule.Corestrict f.hom.toCoalgHom
  have hstab (g : WithConv (G →ₐ[ℚ] ℂ)) :
      g ∈ quotientPointsSubgroup G I (CommAlgCat.of ℚ ℂ) ↔
        ∀ w : ZeroWord B, ∀ v ∈ rationalPart (filtration B w),
          Comodule.endOfPoint (space B w) g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
    rw [restricted_mem_iff B f, mem_filtration_iff B]
    simp only [Comodule.endOfPoint_corestrict]
    rfl
  have htest (g : G →ₐ[ℚ] ℂ) (w : ZeroWord B) (v : space B w)
      (hv : v ∈ rationalPart (filtration B w)) :
      Comodule.endOfPoint (space B w) g (1 ⊗ₜ[ℚ] v) ∈ filtration B w := by
    rw [Comodule.endOfPoint_corestrict]
    exact ho g w v ((mem_classes B w v).mpr hv)
  exact (thm_6_2_over_rat I (space B) (filtration B) hstab htest block hn hnc
    (s.comp j) hk μ hμ (tate_section B s ht (j.comp μ) ha)).1

end Ambient

/-- Theorem 6.2 in common ambient coordinates. The geometric containment
from algebraic correspondences is only needed on complex points. -/
theorem thm_6_2_ambient [Algebra.FiniteType ℚ H] (J : HopfIdeal ℚ H)
    (hinc : quotientPointsSubgroup H (ideal B) (CommAlgCat.of ℚ ℂ) ≤
      quotientPointsSubgroup H J (CommAlgCat.of ℚ ℂ))
    (ho : OrbitAlong B (mkQuotient H J))
    {r : ℕ} (block : Fin r → SL(2, ℂ) →* WithConv (quotient H J →ₐ[ℚ] ℂ))
    (hn : ∀ i, (block i).range.Normal)
    (hc : ∀ i, CrossesDegrees B ((AlgHom.mapDomain (mkQuotient H J).hom).comp (block i)))
    (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ)
    (hk : (s.comp (AlgHom.mapDomain (mkQuotient H J).hom)).ker ≤ ⨆ i, (block i).range)
    (ht : TateCharacter B s) (μ : ℂˣ →* WithConv (quotient H J →ₐ[ℚ] ℂ))
    (ha : ∀ i, HasHodgeAction ((AlgHom.mapDomain (mkQuotient H J).hom).comp μ) (B i)) :
    ideal B = J := by
  have h := thm_6_2_along B (mkQuotient H J) ho block hn hc s hk ht μ ha
  apply le_antisymm
  · intro x hx
    apply (mkQuotient_eq_zero_iff H J x).mp
    exact RingHom.mem_ker.mp (((ideal B).map_eq_bot_iff _).mp h (HopfIdeal.mem_toIdeal.mpr hx))
  · let _ : IsReduced (coordinate B) := HopfAlgebra.isReduced_of_charZero ℚ (coordinate B)
    exact HopfIdeal.le_of_quotientPointsSubgroup_le hinc

/-- Descent of the prime-by-prime equality in the same ambient group.
Over an extension L of the local field K, the supplied local comparison
identifies the connected group with the base change of J. -/
theorem thm_6_2_local (J : HopfIdeal ℚ H) (h : ideal B = J)
    (K L : Type) [Field K] [Field L] [Algebra ℚ K] [Algebra K L]
    (D : HopfIdeal K (baseChange (K := K) H))
    (hD : baseChangeHopfIdeal (K := L) D =
      baseChangeHopfIdeal (K := L) (baseChangeHopfIdeal (K := K) J)) :
    D = baseChangeHopfIdeal (K := K) (ideal B) := by
  rw [h]
  exact baseChangeHopfIdeal_injective (K := L) hD

/-! ## The full linear ambient group for sums of different weights -/

/-- A pure summand with chosen rational basis. -/
structure Summand where
  dim : ℕ
  weight : ℤ
  hs : HodgeStructure (isBaseChange_ratTensorMap ℂ (Fin dim → ℚ)) weight

/-- A finite nonempty family. No common weight is imposed. -/
inductive Family where
  | single (x : Summand)
  | sum (x y : Family)

namespace Family

/-- Index of the projections onto the pure summands. -/
def Index : Family → Type
  | .single _ => Unit
  | .sum x y => x.Index ⊕ y.Index

def part : (P : Family) → P.Index → Summand
  | .single x, _ => x
  | .sum x y, i => Sum.elim x.part y.part i

/-- Coordinate algebra of the product of general linear groups. -/
def ambient : Family → CommHopfAlgCat.{0} ℚ
  | .single x => GeneralLinear.coordinateHopfAlgebra ℚ x.dim
  | .sum x y => CommHopfAlgCat.of ℚ (x.ambient ⊗[ℚ] y.ambient)

instance ambient_finiteType (P : Family) : Algebra.FiniteType ℚ P.ambient := by
  induction P with
  | single x =>
    rw [ambient]
    infer_instance
  | sum x y hx hy =>
    rw [ambient]
    exact Algebra.FiniteType.trans (R := ℚ) (S := x.ambient)
      (A := x.ambient ⊗[ℚ] y.ambient) hx inferInstance

/-- Coordinate maps for the individual linear factors. -/
def factor : (P : Family) → (i : P.Index) →
    GeneralLinear.coordinateHopfAlgebra ℚ (P.part i).dim →ₐc[ℚ] P.ambient
  | .single x, _ => BialgHom.id ℚ (GeneralLinear.coordinateHopfAlgebra ℚ x.dim)
  | .sum x y, i => Sum.rec
      (motive := fun j => GeneralLinear.coordinateHopfAlgebra ℚ ((sum x y).part j).dim
        →ₐc[ℚ] (sum x y).ambient)
      (fun j => Bialgebra.TensorProduct.includeLeft.comp (x.factor j))
      (fun j => Bialgebra.TensorProduct.includeRight.comp (y.factor j)) i

/-- Each pure summand carries the standard comodule of its own GL factor. -/
abbrev generators (P : Family) (i : P.Index) : Betti P.ambient where
  V := Fin (P.part i).dim → ℚ
  action := GeneralLinear.corestrictStandardComodule ℚ _ (P.factor i)
  weight := (P.part i).weight
  hs := (P.part i).hs

/-- The full rational Hodge-tensor group of the direct sum, in coordinates
preserving its Hodge projectors. -/
def mumfordTate (P : Family) := scheme P.generators

variable (A : CommAlgCat.{0} ℚ)

theorem split_points (R S : CommHopfAlgCat.{0} ℚ) :
    Function.Bijective (fun g : WithConv ((R ⊗[ℚ] S) →ₐ[ℚ] A) =>
      (AlgHom.mapDomain Bialgebra.TensorProduct.includeLeft g,
       AlgHom.mapDomain Bialgebra.TensorProduct.includeRight g)) := by
  constructor
  · intro g h he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply WithConv.ofConv_injective
    apply Algebra.TensorProduct.ext
    · simpa only [AlgHom.mapDomain_apply, WithConv.ofConv_toConv,
        Bialgebra.TensorProduct.includeLeft_toAlgHom] using congrArg WithConv.ofConv h₁
    · have hr := congrArg WithConv.ofConv h₂
      simp only [AlgHom.mapDomain_apply, WithConv.ofConv_toConv,
        Bialgebra.TensorProduct.includeRight_toAlgHom] at hr
      exact AlgHom.ext fun x => DFunLike.congr_fun hr x
  · rintro ⟨g, h⟩
    refine ⟨WithConv.toConv (Algebra.TensorProduct.lift g.ofConv h.ofConv
      (fun _ _ => .all _ _)), ?_⟩
    apply Prod.ext <;> apply WithConv.ofConv_injective <;> ext x <;>
      simp [Bialgebra.TensorProduct.includeLeft_toAlgHom,
        Bialgebra.TensorProduct.includeRight_toAlgHom]

theorem factors_bijective (P : Family) :
    Function.Bijective (fun g : WithConv (P.ambient →ₐ[ℚ] A) =>
      fun i : P.Index => AlgHom.mapDomain (P.factor i) g) := by
  induction P with
  | single x =>
    constructor
    · intro g h he
      exact congrFun he ()
    · intro u
      exact ⟨u (), funext fun _ => rfl⟩
  | sum x y hx hy =>
    have hsplit := split_points A x.ambient y.ambient
    constructor
    · intro g h he
      apply hsplit.1
      apply Prod.ext
      · exact hx.1 (funext fun i => congrFun he (Sum.inl i))
      · exact hy.1 (funext fun i => congrFun he (Sum.inr i))
    · intro u
      obtain ⟨g, hg⟩ := hx.2 (fun i => u (Sum.inl i))
      obtain ⟨h, hh⟩ := hy.2 (fun i => u (Sum.inr i))
      obtain ⟨a, ha⟩ := hsplit.2 (g, h)
      refine ⟨a, ?_⟩
      have hl := congrArg Prod.fst ha
      have hr := congrArg Prod.snd ha
      change AlgHom.mapDomain Bialgebra.TensorProduct.includeLeft a = g at hl
      change AlgHom.mapDomain Bialgebra.TensorProduct.includeRight a = h at hr
      subst g h
      funext i
      cases i with
      | inl j => exact congrFun hg j
      | inr j => exact congrFun hh j

/-- On every value algebra the ambient group gives exactly the product
of the full matrix groups, with no relations between the factors. -/
def matrices (P : Family) :
    WithConv (P.ambient →ₐ[ℚ] A) ≃*
      ((i : P.Index) → Matrix.GeneralLinearGroup (Fin (P.part i).dim) A) :=
  (MulEquiv.ofBijective (MonoidHom.pi fun i : P.Index =>
      AlgHom.mapDomain (A := A) (P.factor i)) (factors_bijective A P)).trans
    (MulEquiv.piCongrRight fun i => GeneralLinear.pointsMulEquiv (P.part i).dim)

theorem matrices_apply (P : Family) (g : WithConv (P.ambient →ₐ[ℚ] A)) (i : P.Index) :
    matrices A P g i = GeneralLinear.pointToGeneralLinear (P.part i).dim
      (AlgHom.mapDomain (P.factor i) g) := by
  rw [← GeneralLinear.pointsMulEquiv_apply]
  rfl

/-- In these coordinates, the action on each generator is exactly the
corresponding matrix action. -/
theorem matrices_action (P : Family) (g : WithConv (P.ambient →ₐ[ℚ] A)) (i : P.Index) :
    let _ := (P.generators i).action
    (TensorProduct.piScalarRight ℚ A A (Fin (P.part i).dim)).toLinearMap.comp
        (Comodule.endOfPoint (P.generators i).V g.ofConv) =
      (Matrix.GeneralLinearGroup.toLin (matrices A P g i) :
          (Fin (P.part i).dim → A) →ₗ[A] Fin (P.part i).dim → A).comp
        (TensorProduct.piScalarRight ℚ A A (Fin (P.part i).dim)).toLinearMap := by
  dsimp only
  let _ := GeneralLinear.standardComodule ℚ (P.part i).dim
  rw [Comodule.endOfPoint_corestrict (P.factor i), matrices_apply]
  exact GeneralLinear.piScalarRight_comp_endOfPoint ℚ _ (AlgHom.mapDomain (P.factor i) g)

/-- In full matrix coordinates the scheme cut out by a given ideal J
has exactly the Hodge-preserving tensor automorphisms once the two
defining ideals agree. -/
theorem tensorAut_eq (P : Family) (J : HopfIdeal ℚ P.ambient)
    (h : ideal P.generators = J) :
    tensorAutSubgroup P.generators A =
      (quotientPointsSubgroup P.ambient J A).map
        (Tannaka.fgPointTensorIsoEquiv ℚ P.ambient A).toMonoidHom := by
  rw [tensorAutSubgroup, h, Subgroup.map_equiv_eq_comap_symm']

/-- The corresponding equality of affine group schemes over the rationals. -/
theorem scheme_eq (P : Family) (J : HopfIdeal ℚ P.ambient)
    (h : ideal P.generators = J) :
    P.mumfordTate = (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of ℚ)).functor.obj
      (Opposite.op (quotient P.ambient J)) := by
  rw [← h]
  rfl

end Family

end NonPeriodsDeep.MumfordTate

end

end
