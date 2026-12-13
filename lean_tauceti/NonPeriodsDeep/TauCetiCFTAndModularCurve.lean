-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
public import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
public import TauCeti.AlgebraicGeometry.ModularCurve.FullLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
public import TauCeti.LinearAlgebra.Determinant.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Instances.ZMod

/-!
# Ray-class characters and level structures

For a number field the full ray subgroup controls both the image and the order of a
character. We also derive this subgroup condition from local information for continuous
characters with totally disconnected target. The Galois transfer uses density of the
absolute Artin map given a class formation on the global idèle-class formation.

For modular curves we compute the fibres of the change of level on geometric
structures, the Weil labels and their transformation under Galois and isogenies.
We identify the connected components in the analytic quotient presentation.
Comparison with an algebraic compactification and transport to cohomology
are separate geometric steps.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep

/-! ## Theorem 5.3 and Proposition 6.3. The finite character step -/

section Ray
open IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open Filter Topology

variable {K : Type} [Field K] [NumberField K] {A : Type*} [CommGroup A]

/-- The ray quotient, including the prescribed conditions at infinity, is the
universal target for characters trivial on this ray subgroup. -/
theorem ray_factor_iff (χ : IdeleClassGroup (𝓞 K) K →* A) (m : Modulus K) :
    raySubgroup m ≤ χ.ker ↔ ∃! ψ : RayClassGroup m →* A, ψ.comp (rayClassQuotient m) = χ := by
  rw [← ker_rayClassQuotient]
  constructor
  · intro h
    let ψ := (rayClassQuotient m).liftOfSurjective (rayClassQuotient_surjective m) ⟨χ, h⟩
    have hψ : ψ.comp (rayClassQuotient m) = χ :=
      MonoidHom.ext fun x => MonoidHom.liftOfRightInverse_comp_apply _ _
        (Function.rightInverse_surjInv (rayClassQuotient_surjective m)) ⟨χ, h⟩ x
    refine ⟨ψ, hψ, fun η hη => MonoidHom.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := rayClassQuotient_surjective m y
    exact DFunLike.congr_fun (hη.trans hψ.symm) x
  · rintro ⟨ψ, rfl, -⟩ x hx
    exact (congrArg ψ (MonoidHom.mem_ker.mp hx)).trans (map_one ψ)

/-- The order divides the ray class number, with a finite image even when the
coefficient group is infinite and contains infinitely many roots of unity. -/
theorem ray_finite_order (χ : IdeleClassGroup (𝓞 K) K →* A) {m : Modulus K}
    (h : raySubgroup m ≤ χ.ker) :
    (Set.range χ).Finite ∧ χ ^ Nat.card (RayClassGroup m) = 1 ∧ IsOfFinOrder χ := by
  obtain ⟨ψ, rfl, -⟩ := (ray_factor_iff χ m).mp h
  have hp : (ψ.comp (rayClassQuotient m)) ^ Nat.card (RayClassGroup m) = 1 := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one,
      MonoidHom.one_apply]
  exact ⟨(Set.finite_range ψ).subset (by rintro _ ⟨x, rfl⟩; exact ⟨rayClassQuotient m x, rfl⟩), hp,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hp⟩⟩

/-- Admissibility is relative to an extension. The character must kill its norms. -/
theorem finite_order_of_admissible {L : Type} [Field L] [NumberField L] [Algebra K L]
    (χ : IdeleClassGroup (𝓞 K) K →* A) {m : Modulus K} (hm : IsAdmissibleModulus K L m)
    (hn : (ideleClassNormMap K L).range ≤ χ.ker) :
    (∃! ψ : RayClassGroup m →* A, ψ.comp (rayClassQuotient m) = χ) ∧ IsOfFinOrder χ := by
  have hr := (isAdmissibleModulus_iff.mp hm).trans hn
  exact ⟨(ray_factor_iff χ m).mp hr, (ray_finite_order χ hr).2.2⟩

/-- Finite products of the local coordinates converge in the restricted product.
The finite coordinates of all the partial products are integral units outside
the same finite set as those of the limit. -/
theorem tendsto_local_factors (x : IdeleGroup (𝓞 K) K) :
    Tendsto (fun s : Finset (HeightOneSpectrum (𝓞 K)) =>
      (∏ w, IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord x)) *
        ∏ v ∈ s, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x))
      atTop (𝓝 x) := by
  classical
  let e := IdeleGroup.localUnitsEquiv (𝓞 K) K
  have he : Topology.IsEmbedding e := e.toHomeomorph.isEmbedding
  apply he.tendsto_nhds_iff.mpr
  rw [Prod.tendsto_iff]
  constructor
  · apply tendsto_pi_nhds.mpr
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards with s
    simp only [Function.comp_apply, e, IdeleGroup.localUnitsEquiv_apply_fst]
    simp only [map_mul, map_prod,
      InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Finset.prod_const_one, mul_one]
    rw [Finset.prod_eq_single w
      (fun v _ h => InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w h.symm _)
      (fun h => (h (Finset.mem_univ _)).elim),
      InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
  · let T := {v : HeightOneSpectrum (𝓞 K) |
      (e x).2 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}
    have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (e x).2.property
    refine (tendsto_restrictedProduct_iff_of_eventually_mem hT ?_ (fun _ hv => hv)).mpr ?_
    · filter_upwards with s
      intro v hv
      change (e x).2 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units at hv
      simp only [Function.comp_apply, e, IdeleGroup.localUnitsEquiv_apply_snd] at hv ⊢
      rw [map_mul, HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion]
      simp only [map_prod,
        HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Finset.prod_const_one, one_mul]
      split
      · exact hv
      · exact one_mem _
    · intro v
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum (𝓞 K)))] with s hs
      have hv : v ∈ s := hs (Finset.mem_singleton_self _)
      simp only [Function.comp_apply, e, IdeleGroup.localUnitsEquiv_apply_snd]
      rw [map_mul, HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion]
      simp only [ite_eq_left hv, map_prod,
        HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Finset.prod_const_one, one_mul]

variable [TopologicalSpace A] [T2Space A]

/-- At the exceptional places it suffices to kill a neighbourhood of one.
At the remaining finite places all units must be killed. The archimedean
condition follows from total disconnectedness, as for ℓ-adic coefficients. -/
theorem exists_ray_of_local_units [TotallyDisconnectedSpace A]
    (χ : IdeleClassGroup (𝓞 K) K →* A) (hc : Continuous χ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, ∀ᶠ u in 𝓝 (1 : (v.adicCompletion K)ˣ),
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1)
    (hu : ∀ v ∉ S, ∀ u ∈ unitFiltration (v.adicCompletion K) 0,
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1) :
    ∃ m : Modulus K, raySubgroup m ≤ χ.ker := by
  classical
  have hn (v : HeightOneSpectrum (𝓞 K)) :
      ∃ n : ℕ, ∀ u ∈ unitFiltration (v.adicCompletion K) n,
        χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1 := by
    by_cases hv : v ∈ S
    · obtain ⟨n, -, h⟩ := (hasBasis_nhds_one_unitFiltration (K := v.adicCompletion K)).mem_iff.mp
        (hS v hv)
      exact ⟨n, fun _ h' => h h'⟩
    · exact ⟨0, hu v hv⟩
  choose n hn using hn
  let m : Modulus K := ⟨∏ v ∈ S, v.asIdeal ^ n v, by
    rw [ne_eq, ← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot), Finset.univ⟩
  refine ⟨m, fun c h => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp h
  let f := χ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K))
  have hf : Continuous f := hc.comp QuotientGroup.continuous_mk
  change f x = 1
  apply tendsto_nhds_unique (hf.continuousAt.tendsto.comp (tendsto_local_factors x))
  apply tendsto_const_nhds.congr'
  filter_upwards with s
  rw [Function.comp_apply, map_mul, map_prod, map_prod]
  symm
  have hi (w : InfinitePlace K) :
      f (IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord x)) = 1 := by
    have hmem := ofCompletion_mem_connectedComponentOfOne (R := 𝓞 K) w
      (w.ideleInfiniteCoord x) (fun hw =>
        ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hx (w := ⟨w, hw⟩)
          (Finset.mem_univ _))
    have him := hf.image_connectedComponent_subset 1 ⟨_, hmem, rfl⟩
    rwa [map_one, connectedComponent_eq_singleton, Set.mem_singleton_iff] at him
  rw [Finset.prod_eq_one (fun w _ => hi w), one_mul]
  refine Finset.prod_eq_one fun v _ => ?_
  change χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x)) = 1
  have hv := ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v
  by_cases hvs : v ∈ S
  · exact hn v _ (unitFiltration_antitone ((m.pow_dvd_finitePart_iff_le_exponent v).mp
      (Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ n w) hvs)) hv)
  · exact hu v hvs _ (unitFiltration_antitone (Nat.zero_le _) hv)

/-- Serre's local algebraicity input is expressed by the local kernel hypotheses.
No finiteness of the global image is assumed. -/
theorem finite_order_of_local_units [TotallyDisconnectedSpace A]
    (χ : IdeleClassGroup (𝓞 K) K →* A) (hc : Continuous χ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, ∀ᶠ u in 𝓝 (1 : (v.adicCompletion K)ˣ),
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1)
    (hu : ∀ v ∉ S, ∀ u ∈ unitFiltration (v.adicCompletion K) 0,
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1) :
    (∃ m : Modulus K, ∃! ψ : RayClassGroup m →* A, ψ.comp (rayClassQuotient m) = χ) ∧
      (Set.range χ).Finite ∧ IsOfFinOrder χ := by
  obtain ⟨m, hm⟩ := exists_ray_of_local_units χ hc S hS hu
  have h := ray_finite_order χ hm
  exact ⟨⟨m, (ray_factor_iff χ m).mp hm⟩, h.1, h.2.2⟩

/-- Pull a continuous Galois character back along the absolute Artin map.
The class formation on the global idèle classes is a parameter. -/
def artinPullback (cf : ClassFormation (globalFormation K)) (ρ : AbsoluteGaloisGroup K →ₜ* A) :
    IdeleClassGroup (𝓞 K) K →* A where
  toFun x := TopologicalAbelianization.lift ρ
    (cf.absoluteArtinMap (globalGroundEquiv K (.ofMul x))).toMul
  map_one' := by simp
  map_mul' := by intros; simp

/-- From the ray condition for the Artin pullback to the *Galois* character.
Density suffices since a continuous image of the dense set lands in a fixed
finite subgroup of a Hausdorff group. -/
theorem galois_finite_order_of_ray (cf : ClassFormation (globalFormation K))
    (ρ : AbsoluteGaloisGroup K →ₜ* A) {m : Modulus K}
    (h : raySubgroup m ≤ (artinPullback cf ρ).ker) :
    Set.range ρ = Set.range (artinPullback cf ρ) ∧
      IsOfFinOrder (ρ : AbsoluteGaloisGroup K →* A) := by
  have hf := (ray_finite_order _ h).1
  have he : Set.range ρ = Set.range (artinPullback cf ρ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      rw [← TopologicalAbelianization.lift_mk ρ g]
      refine cf.denseRange_absoluteArtinMap.induction_on
        (p := fun z => TopologicalAbelianization.lift ρ z.toMul ∈ Set.range (artinPullback cf ρ))
        (.ofMul g) (hf.isClosed.preimage (TopologicalAbelianization.lift ρ).continuous) ?_
      intro a
      obtain ⟨x, rfl⟩ := (globalGroundEquiv K).surjective a
      exact ⟨x.toMul, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
        (cf.absoluteArtinMap (globalGroundEquiv K (.ofMul x))).toMul
      exact ⟨g, (TopologicalAbelianization.lift_mk ρ g).symm.trans
        (congrArg (TopologicalAbelianization.lift ρ) hg)⟩
  refine ⟨he, isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (RayClassGroup m), Nat.card_pos, MonoidHom.ext fun g => ?_⟩⟩
  have hg : ρ g ∈ Set.range (artinPullback cf ρ) := by rw [← he]; exact ⟨g, rfl⟩
  obtain ⟨x, hx⟩ := hg
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  change ρ g ^ _ = _
  rw [← hx, ← MonoidHom.pow_apply, (ray_finite_order _ h).2.1, MonoidHom.one_apply]

/-- The Galois application with local assumptions only on the continuous
Artin pullback, including the ramified places over the coefficient prime. -/
theorem galois_finite_order_of_local_units [TotallyDisconnectedSpace A]
    (cf : ClassFormation (globalFormation K)) (ρ : AbsoluteGaloisGroup K →ₜ* A)
    (hc : Continuous (artinPullback cf ρ)) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, ∀ᶠ u in 𝓝 (1 : (v.adicCompletion K)ˣ),
      artinPullback cf ρ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1)
    (hu : ∀ v ∉ S, ∀ u ∈ unitFiltration (v.adicCompletion K) 0,
      artinPullback cf ρ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1) :
    (Set.range ρ).Finite ∧ IsOfFinOrder (ρ : AbsoluteGaloisGroup K →* A) := by
  obtain ⟨m, hm⟩ := exists_ray_of_local_units (artinPullback cf ρ) hc S hS hu
  obtain ⟨he, ho⟩ := galois_finite_order_of_ray cf ρ hm
  exact ⟨he.symm ▸ (ray_finite_order _ hm).1, ho⟩

end Ray

/-! ## Proposition 5.1. Full level, marked points, and cyclic subgroups -/

section Levels
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem
open scoped MatrixGroups

universe u
variable {B : Scheme.{u}} {M N : ℕ} [NeZero M] [NeZero N]

/-- Full fibrewise bases define full Drinfeld level structures by the same sections. -/
def drinfeldFull (B : Scheme.{u}) (M : ℕ) [NeZero M] : gammaNaive B M ⟶ gamma B M where
  app X := TypeCat.ofHom fun α => (gammaEquiv X.unop).symm
    ⟨(naiveLevelEquiv X.unop α).1, (naiveLevelEquiv X.unop α).2.isDrinfeldBasis⟩
  naturality X Y f := by
    ext α : 3
    apply (gammaEquiv Y.unop).injective
    apply Subtype.ext
    simp only [op_unop, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      TypeCat.Fun.toFun_apply, Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop f, gammaEquiv_map, naiveLevelEquiv_map, Equiv.apply_symm_apply]

theorem drinfeldFull_injective (X : EllObj B) :
    Function.Injective ((drinfeldFull B M).app (op X)) := by
  intro α β h
  apply (naiveLevelEquiv X).injective
  apply Subtype.ext
  simpa [drinfeldFull] using congrArg (fun z => (gammaEquiv X z).1) h

/-- A Drinfeld marked point classifies an arrow to the fine Y₁(N) for N ≥ 4,
with invertible N. Its underlying cyclic subgroup is determined by that arrow. -/
def markedArrow (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    (X : EllObj B) (P : (gammaOne B N).obj (op X)) : X ⟶ EllObj.yOne B N hN :=
  (gammaOneNaiveRepresentableBy hN h4).homEquiv.symm
    ((gammaOneToGammaOneNaive B N hN).app (op X) P)

theorem markedArrow_injective (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    (X : EllObj B) : Function.Injective (markedArrow hN h4 X) :=
  (gammaOneNaiveRepresentableBy hN h4).homEquiv.symm.injective.comp
    ((mono_iff_injective _).mp (inferInstance :
      Mono ((gammaOneToGammaOneNaive B N hN).app (op X))))

/-- The Y₀(N) datum is the divisor of multiples of the universal point pulled
back along the classifying arrow, including over nonreduced bases. -/
theorem cyclic_from_markedArrow (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    (X : EllObj B) (P : (gammaOne B N).obj (op X)) :
    (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X) P)).1 =
      X.curve.multiplesDivisor
        ((naiveLevelEquiv X ((gammaOneNaiveRepresentableBy hN h4).homEquiv
          (markedArrow hN h4 X P))).1 (.ofAdd 1)) N := by
  have : Fact (1 < N) := ⟨by omega⟩
  rw [gammaZeroEquiv_gammaOneToGammaZero_app, markedArrow, Equiv.apply_symm_apply,
    naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply, ZMod.val_one, pow_one]

/-- Reduction of level by N ∣ M. The generator is (0,M/N) in the column
convention so that the Scholl convention on matrices will use the bottom row. -/
def levelGenerator (h : N ∣ M) : Multiplicative (ZMod N) →* Multiplicative (ZMod M × ZMod M) :=
  (zmodMonoidHomEquiv N _).symm ⟨.ofAdd (0, ((M / N : ℕ) : ZMod M)), by
    rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, smul_zero, nsmul_eq_mul,
      ← Nat.cast_mul, Nat.mul_div_cancel' h, ZMod.natCast_self]
    rfl⟩

omit [NeZero M] in
theorem levelGenerator_one (h : N ∣ M) :
    levelGenerator h (.ofAdd 1) = .ofAdd (0, ((M / N : ℕ) : ZMod M)) := by
  rw [levelGenerator, ← coe_zmodMonoidHomEquiv_apply, Equiv.apply_symm_apply]

theorem levelGenerator_injective (h : N ∣ M) : Function.Injective (levelGenerator h) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  simp only [levelGenerator, zmodMonoidHomEquiv_symm_apply, ← ofAdd_nsmul,
    Multiplicative.ofAdd.injective.eq_iff, Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq] at hxy
  have he := hxy.2
  rw [mul_comm, mul_comm _ (↑(M / N) : ZMod M), ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff] at he
  have he' : M / N * x.val ≡ M / N * y.val [MOD M / N * N] := by
    rwa [Nat.div_mul_cancel h]
  have hd : M / N ≠ 0 := fun e => NeZero.ne M (by rw [← Nat.div_mul_cancel h, e, zero_mul])
  have := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.ModEq.mul_left_cancel' hd he')
  simpa using congrArg Multiplicative.ofAdd this

/-- Forget the full basis except for its specified point of order N. -/
def fullToOne (B : Scheme.{u}) (h : N ∣ M) : gammaNaive B M ⟶ gammaOneNaive B N :=
  naiveLevelMap B (levelGenerator h) (levelGenerator_injective h)

/-- The arrow to the fine Y₁(N) classified by the point obtained from full level. -/
def fullArrow (h : N ∣ M) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    (X : EllObj B) (α : (gammaNaive B M).obj (op X)) : X ⟶ EllObj.yOne B N hN :=
  (gammaOneNaiveRepresentableBy hN h4).homEquiv.symm ((fullToOne B h).app (op X) α)

theorem fullArrow_point (h : N ∣ M) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h4 : 4 ≤ N) (X : EllObj B) (α : (gammaNaive B M).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneNaiveRepresentableBy hN h4).homEquiv
      (fullArrow h hN h4 X α))).1 (.ofAdd 1) =
        (naiveLevelEquiv X α).1 (.ofAdd (0, ((M / N : ℕ) : ZMod M))) := by
  rw [fullArrow, Equiv.apply_symm_apply, fullToOne, naiveLevelEquiv_naiveLevelMap_app,
    MonoidHom.comp_apply, levelGenerator_one]

omit [NeZero M] [NeZero N] in
theorem scholl_row_mul (h : N ∣ M) (g k : GL (Fin 2) (ZMod M))
    (hg : ∀ j, ZMod.castHom h (ZMod N) (g 1 j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j)
    (j : Fin 2) : ZMod.castHom h (ZMod N) ((g * k : GL (Fin 2) (ZMod M)) 1 j) =
      ZMod.castHom h (ZMod N) (k 1 j) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, hg, hg]
  simp

/-- The subgroup with bottom row (0,1) modulo N. -/
def schollUOne (h : N ∣ M) : Subgroup (GL (Fin 2) (ZMod M)) where
  carrier := {g | ∀ j, ZMod.castHom h (ZMod N) (g 1 j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j}
  one_mem' := by
    intro j
    fin_cases j <;> simp [Matrix.one_apply, -ZMod.castHom_apply]
  mul_mem' := fun hg hk j => (scholl_row_mul h _ _ hg j).trans (hk j)
  inv_mem' := by
    intro g hg j
    rw [← scholl_row_mul h g _ hg j, mul_inv_cancel]
    fin_cases j <;> simp [Matrix.one_apply, -ZMod.castHom_apply]

/-- Transpose exchanges the paper's row convention with the columns of the
change of basis in the moduli problem. It preserves the determinant. -/
def levelTranspose (g : GL (Fin 2) (ZMod M)) : GL (Fin 2) (ZMod M) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.transpose g.val)
    (by rw [Matrix.det_transpose]; exact g.det.isUnit)

omit [NeZero M] in
theorem levelTranspose_det (g : GL (Fin 2) (ZMod M)) : (levelTranspose g).det = g.det :=
  Units.ext (Matrix.det_transpose g.val)

omit [NeZero M] [NeZero N] in
/-- Surjectivity uses diag(u,1), which works even at the small levels. -/
theorem schollUOne_det_surjective (h : N ∣ M) (u : (ZMod M)ˣ) :
    ∃ g ∈ schollUOne h, g.det = u := by
  let g := Matrix.GeneralLinearGroup.mk'' !![(u : ZMod M), 0; 0, 1]
    (by simp [Matrix.det_fin_two])
  refine ⟨g, ?_, Units.ext ?_⟩
  · change ∀ j, ZMod.castHom h (ZMod N) (g 1 j) = _
    intro j
    fin_cases j <;> simp [g, Matrix.one_apply, -ZMod.castHom_apply]
  · simp [g, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

omit [NeZero N] in
theorem level_mul_eq_iff (h : N ∣ M) (x y : ZMod M) :
    x * ↑(M / N) = y * ↑(M / N) ↔
      ZMod.castHom h (ZMod N) x = ZMod.castHom h (ZMod N) y := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ZMod M) = x := ⟨_, ZMod.natCast_zmod_val x⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ZMod M) = y := ⟨_, ZMod.natCast_zmod_val y⟩
  rw [map_natCast, map_natCast, mul_comm, mul_comm (b : ZMod M), ← Nat.cast_mul,
    ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  have hd : M / N ≠ 0 := fun e => NeZero.ne M (by rw [← Nat.div_mul_cancel h, e, zero_mul])
  constructor
  · intro he
    apply Nat.ModEq.mul_left_cancel' hd
    rwa [Nat.div_mul_cancel h]
  · intro he
    simpa only [Nat.div_mul_cancel h] using he.mul_left' (M / N)

/-- Scholl's U₁(N) inside GL₂(Z/M) is precisely the stabilizer of the
order-N vector used in the change of level. -/
theorem schollUOne_iff (h : N ∣ M) (g : GL (Fin 2) (ZMod M)) :
    g ∈ schollUOne h ↔
    (zmodProdMulAutEquiv M (levelTranspose g)).toMonoidHom.comp (levelGenerator h) =
      levelGenerator h := by
  rw [← (zmodMonoidHomEquiv N _).injective.eq_iff, Subtype.ext_iff,
    coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply, MonoidHom.comp_apply,
    levelGenerator_one, MulEquiv.coe_toMonoidHom, zmodProdMulAutEquiv_apply]
  simp only [mul_zero, zero_add, Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq]
  change (∀ j, ZMod.castHom h (ZMod N) (g 1 j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j) ↔
    g 1 0 * ↑(M / N) = 0 ∧ g 1 1 * ↑(M / N) = ↑(M / N)
  have hz := level_mul_eq_iff h (g 1 0) 0
  have ho := level_mul_eq_iff h (g 1 1) 1
  rw [zero_mul, map_zero] at hz
  rw [_root_.one_mul, map_one] at ho
  rw [hz, ho]
  simp [Fin.forall_fin_two, -ZMod.castHom_apply]

/-- For all levels, including N ≤ 3, the map of moduli problems is
unchanged under U₁(N). -/
theorem fullToOne_invariant (h : N ∣ M) {g : GL (Fin 2) (ZMod M)}
    (hg : g ∈ schollUOne h) (X : EllObj B) (α : (gammaNaive B M).obj (op X)) :
    (fullToOne B h).app (op X)
      ((gammaNaiveAction B M (.op (levelTranspose g))).asIso.hom.app (op X) α) =
    (fullToOne B h).app (op X) α := by
  apply (naiveLevelEquiv X).injective
  apply Subtype.ext
  rw [fullToOne, naiveLevelEquiv_naiveLevelMap_app, naiveLevelEquiv_naiveLevelMap_app,
    naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op, MonoidHom.comp_assoc,
    (schollUOne_iff h g).mp hg]

end Levels

/-! ## Weil labels of the geometric full-level structures -/

section Geometric
universe u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem
open TauCeti.Isogeny WeierstrassCurve
open scoped MatrixGroups

variable {K : Type u} [Field K] [DecidableEq K] [IsSepClosed K]
  (W : WeierstrassCurve K) [W.IsElliptic] {M : ℕ} [NeZero M]
  {B : Scheme.{u}} (b : Spec (.of K) ⟶ B)

/-- The object of Ell/B defined by a geometric Weierstrass curve over b. -/
abbrev geometricEll : EllObj B := ⟨_, b, W.toEllipticCurveGeom⟩

/-- The fibre of the naive full-level problem at this elliptic curve. -/
abbrev fullFibre (M : ℕ) := (gammaNaive B M).obj (op (geometricEll W b))

omit [DecidableEq K] [NeZero M] in
theorem fullFibre_nonempty (hM : (M : K) ≠ 0) : Nonempty (fullFibre W b M) := by
  obtain ⟨φ, hφ⟩ := W.toEllipticCurveGeom.exists_isFiberwiseInjective hM
  exact ⟨(naiveLevelEquiv (geometricEll W b)).symm ⟨φ, hφ⟩⟩

/-- Change basis on the right in the Katz–Mazur column convention. -/
abbrev changeFrame (α : fullFibre W b M) (g : GL (Fin 2) (ZMod M)) : fullFibre W b M :=
  (gammaNaiveAction B M (.op g)).asIso.hom.app (op (geometricEll W b)) α

omit [DecidableEq K] [NeZero M] in
theorem frames_transitive (hM : (M : K) ≠ 0) (α β : fullFibre W b M) :
    ∃! g : GL (Fin 2) (ZMod M), β = changeFrame W b α g := by
  let X := geometricEll W b
  obtain ⟨g, hg, hu⟩ := EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp
    W.toEllipticCurveGeom hM (naiveLevelEquiv X α).2 (naiveLevelEquiv X β).2
  refine ⟨g, (naiveLevelEquiv X).injective (Subtype.ext ?_), fun k hk => hu k ?_⟩
  · rw [changeFrame, naiveLevelEquiv_gammaNaiveAction_hom_app]
    exact hg
  · rw [hk, changeFrame, naiveLevelEquiv_gammaNaiveAction_hom_app]
    rfl

omit [DecidableEq K] in
/-- On a geometric curve two full structures induce the same order-N point
exactly when they differ by Scholl's subgroup, with the indicated transpose. -/
theorem fullToOne_fibres (hM : (M : K) ≠ 0) {N : ℕ} [NeZero N] (h : N ∣ M)
    (α β : fullFibre W b M) :
    (fullToOne B h).app (op (geometricEll W b)) β =
      (fullToOne B h).app (op (geometricEll W b)) α ↔
    ∃ g ∈ schollUOne h, β = changeFrame W b α (levelTranspose g) := by
  constructor
  · intro he
    obtain ⟨k, rfl, -⟩ := frames_transitive W b hM α β
    have hkk : levelTranspose (levelTranspose k) = k := Units.ext rfl
    refine ⟨levelTranspose k, (schollUOne_iff h _).mpr ?_, by rw [hkk]⟩
    rw [hkk]
    let X := geometricEll W b
    have hi := (EllipticCurveGeom.isFiberwiseInjective_iff_injective W.toEllipticCurveGeom
      _).mp (naiveLevelEquiv X α).2
    have he' := congrArg (fun t => (naiveLevelEquiv X t).1) he
    rw [fullToOne, naiveLevelEquiv_naiveLevelMap_app, naiveLevelEquiv_naiveLevelMap_app,
      changeFrame, naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op,
      MonoidHom.comp_assoc] at he'
    exact MonoidHom.ext fun z => hi (DFunLike.congr_fun he' z)
  · rintro ⟨g, hg, rfl⟩
    exact fullToOne_invariant h hg _ α

/-- Convert the actual level structure, via the kernel of multiplication by M,
into a linear isomorphism with the affine M-torsion used by the Weil pairing. -/
def torsionFrame (hM : (M : K) ≠ 0) (α : fullFibre W b M) :
    (ZMod M × ZMod M) ≃ₗ[ZMod M] AddSubgroup.torsionBy W.toAffine.Point (M : ℤ) :=
  let φ := naiveLevelEquiv (geometricEll W b) α
  let E := W.toEllipticCurveGeom
  let hi := (EllipticCurveGeom.isFiberwiseInjective_iff_injective E _).mp φ.2
  let hr := (EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker E hM _).mp φ.2
  let e := (MonoidHom.ofInjective hi).trans ((MulEquiv.subgroupCongr hr).trans
    ((E.torsionPointsMulEquiv M _).symm.trans (W.toEllipticCurveGeomTorsionPointsMulEquiv M)))
  let f := AddEquiv.toMultiplicative.symm e
  { f with map_smul' := ZMod.map_smul f }

omit [NeZero M] in
theorem torsionFrame_apply (hM : (M : K) ≠ 0) (α : fullFibre W b M) (z : ZMod M × ZMod M) :
    (torsionFrame W b hM α z : W.toAffine.Point) =
      (W.toEllipticCurveGeomPointsMulEquiv
        ((naiveLevelEquiv (geometricEll W b) α).1 (.ofAdd z))).toAdd := by
  simp [torsionFrame, -WeierstrassCurve.toAdd_toEllipticCurveGeomPointsMulEquiv]
  rfl

omit [NeZero M] in
theorem torsionFrame_change (hM : (M : K) ≠ 0) (α : fullFibre W b M)
    (g : GL (Fin 2) (ZMod M)) (x y : ZMod M) :
    torsionFrame W b hM (changeFrame W b α g) (x, y) =
      torsionFrame W b hM α (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  apply Subtype.ext
  rw [torsionFrame_apply, torsionFrame_apply, changeFrame, naiveLevelEquiv_gammaNaiveAction_hom_app,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulOpposite.unop_op, zmodProdMulAutEquiv_apply]

/-- The actual Weil pairing of the two sections in the given basis. -/
def frameWeil (hM : (M : K) ≠ 0) (α : fullFibre W b M) : Additive (rootsOfUnity M K) :=
  weilPairingBilin W M hM (torsionFrame W b hM α (1, 0)) (torsionFrame W b hM α (0, 1))

theorem frameWeil_primitive (hM : (M : K) ≠ 0) (α : fullFibre W b M) :
    IsPrimitiveRoot (((frameWeil W b hM α).toMul : Kˣ) : K) M := by
  let basis := (Module.Basis.finTwoProd (ZMod M)).map (torsionFrame W b hM α)
  refine IsPrimitiveRoot.coe_units_iff.2 <| IsPrimitiveRoot.coe_submonoidClass_iff.2
    ⟨by rw [← toMul_nsmul, nsmul_additive_rootsOfUnity_eq_zero, toMul_zero],
    fun l hl => (ZMod.natCast_eq_zero_iff l M).1 <|
      (isAlt_weilPairingBilin W M hM).eq_zero_of_smul_apply_basis_eq_zero basis
        (separatingLeft_weilPairingBilin W M hM) ?_⟩
  simp only [basis, Module.Basis.map_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Nat.cast_smul_eq_nsmul]
  exact Additive.toMul.injective (by simpa [toMul_nsmul, frameWeil] using hl)

/-- The change-of-basis law, valid for composite M. -/
theorem frameWeil_change (hM : (M : K) ≠ 0) (α : fullFibre W b M)
    (g : GL (Fin 2) (ZMod M)) :
    frameWeil W b hM (changeFrame W b α g) = (g.det : ZMod M) • frameWeil W b hM α := by
  let f := torsionFrame W b hM α
  let ω := weilPairingBilin W M hM
  have hf (x y : ZMod M) : f (x, y) = x • f (1, 0) + y • f (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have alt := isAlt_weilPairingBilin W M hM
  rw [frameWeil, torsionFrame_change, torsionFrame_change, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_two]
  simp only [mul_zero, _root_.mul_one, zero_add, add_zero]
  change ω (f (_, _)) (f (_, _)) = _ • ω (f (1, 0)) (f (0, 1))
  rw [hf (g 0 0) (g 1 0), hf (g 0 1) (g 1 1)]
  have hω : ω.IsAlt := alt
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hω (f (1, 0)),
    hω (f (0, 1)), ← hω.neg (f (1, 0)) (f (0, 1)), smul_zero, zero_add, add_zero,
    smul_neg, smul_smul, sub_eq_add_neg]
  rw [mul_comm (g 1 1) (g 0 0), add_smul, neg_smul, add_comm]

/-- Fix one reference frame, or equivalently its primitive Weil value.
A label is taken in the unit group even for composite M. -/
def frameLabel (hM : (M : K) ≠ 0) (α₀ α : fullFibre W b M) : (ZMod M)ˣ :=
  ((frames_transitive W b hM α₀ α).exists.choose).det

theorem frameWeil_label (hM : (M : K) ≠ 0) (α₀ α : fullFibre W b M) :
    frameWeil W b hM α =
      (frameLabel W b hM α₀ α : ZMod M) • frameWeil W b hM α₀ :=
  (congrArg (frameWeil W b hM) (frames_transitive W b hM α₀ α).exists.choose_spec).trans
    (frameWeil_change W b hM α₀ _)

theorem frameWeil_cancel (hM : (M : K) ≠ 0) (α : fullFibre W b M)
    {r s : ZMod M} (he : r • frameWeil W b hM α = s • frameWeil W b hM α) : r = s := by
  apply sub_eq_zero.mp
  apply (isAlt_weilPairingBilin W M hM).eq_zero_of_smul_apply_basis_eq_zero
    ((Module.Basis.finTwoProd (ZMod M)).map (torsionFrame W b hM α))
    (separatingLeft_weilPairingBilin W M hM)
  simpa only [sub_smul, sub_eq_zero, Module.Basis.map_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, frameWeil] using he

theorem frameLabel_change (hM : (M : K) ≠ 0) (α₀ α : fullFibre W b M)
    (g : GL (Fin 2) (ZMod M)) :
    frameLabel W b hM α₀ (changeFrame W b α g) = g.det * frameLabel W b hM α₀ α := by
  apply Units.ext
  apply frameWeil_cancel W b hM α₀
  rw [← frameWeil_label, frameWeil_change, frameWeil_label W b hM α₀ α, Units.val_mul,
    mul_smul]

/-- Equal Weil labels are exactly the orbits of determinant-one basis changes
in this fibre. This assertion concerns full structures on one geometric curve. -/
theorem frameLabel_eq_iff (hM : (M : K) ≠ 0) (α₀ α β : fullFibre W b M) :
    frameLabel W b hM α₀ β = frameLabel W b hM α₀ α ↔
      ∃ g : GL (Fin 2) (ZMod M), g.det = 1 ∧ β = changeFrame W b α g := by
  constructor
  · intro h
    obtain ⟨g, rfl, -⟩ := frames_transitive W b hM α β
    rw [frameLabel_change] at h
    exact ⟨g, mul_right_cancel (h.trans (_root_.one_mul _).symm), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    rw [frameLabel_change, hg, _root_.one_mul]

/-- A change of full level realizing any requested Weil label can be made
without changing the given level-N point. -/
theorem prop_5_1_transitive_labels (hM : (M : K) ≠ 0) (α₀ α : fullFibre W b M)
    {N : ℕ} [NeZero N] (h : N ∣ M) (a : (ZMod M)ˣ) :
    ∃ g ∈ schollUOne h,
      let β := changeFrame W b α (levelTranspose g)
      frameLabel W b hM α₀ β = a ∧ (fullToOne B h).app (op (geometricEll W b)) β =
        (fullToOne B h).app (op (geometricEll W b)) α := by
  obtain ⟨g, hg, hd⟩ := schollUOne_det_surjective h (a / frameLabel W b hM α₀ α)
  refine ⟨g, hg, ?_, fullToOne_invariant h hg _ α⟩
  rw [frameLabel_change, levelTranspose_det, hd, div_mul_cancel]

omit [NeZero M] in
/-- Applying a torsion automorphism to a basis again gives a full structure,
with no choice of an additional geometric comparison. -/
theorem exists_frame_of_aut (hM : (M : K) ≠ 0) (α : fullFibre W b M)
    (σ : AddAut (AddSubgroup.torsionBy W.toAffine.Point (M : ℤ))) :
    ∃ β : fullFibre W b M, ∀ z, torsionFrame W b hM β z = σ (torsionFrame W b hM α z) := by
  let f := (torsionFrame W b hM α).toAddEquiv
  obtain ⟨g, hg⟩ := (zmodProdMulAutEquiv M).surjective
    (AddEquiv.toMultiplicative ((f.trans σ).trans f.symm))
  refine ⟨changeFrame W b α g, ?_⟩
  rintro ⟨x, y⟩
  rw [torsionFrame_change]
  have he := DFunLike.congr_fun hg (.ofAdd (x, y))
  rw [zmodProdMulAutEquiv_apply] at he
  exact f.eq_symm_apply.mp (Multiplicative.ofAdd.injective he)

variable {F : Type*} [Field F] [Algebra F K] (E : WeierstrassCurve F) [E.IsElliptic]

/-- Galois action on a level basis multiplies its Weil label by the mod-M
cyclotomic character. The reference root is held fixed when reading labels. -/
theorem frameLabel_galois (hM : (M : K) ≠ 0) (α₀ α : fullFibre (E⁄K) b M)
    (σ : K ≃ₐ[F] K) :
    ∃ β : fullFibre (E⁄K) b M,
      (∀ z, torsionFrame (E⁄K) b hM β z =
        (E.torsionGaloisAction M σ).toAdd (torsionFrame (E⁄K) b hM α z)) ∧
      frameLabel (E⁄K) b hM α₀ β =
        modularCyclotomicCharacter K ((frameWeil_primitive (E⁄K) b hM α₀).card_rootsOfUnity)
          σ.toRingEquiv * frameLabel (E⁄K) b hM α₀ α := by
  obtain ⟨β, hβ⟩ := exists_frame_of_aut (E⁄K) b hM α (E.torsionGaloisAction M σ).toAdd
  refine ⟨β, hβ, Units.ext (frameWeil_cancel (E⁄K) b hM α₀ ?_)⟩
  rw [← frameWeil_label, Units.val_mul, mul_smul, ← frameWeil_label]
  let χ := modularCyclotomicCharacter K
    ((frameWeil_primitive (E⁄K) b hM α₀).card_rootsOfUnity) σ.toRingEquiv
  change frameWeil (E⁄K) b hM β = (χ : ZMod M) • frameWeil (E⁄K) b hM α
  have hσ : frameWeil (E⁄K) b hM β =
      Additive.ofMul (restrictRootsOfUnity σ M (frameWeil (E⁄K) b hM α).toMul) := by
    unfold frameWeil
    rw [hβ, hβ, weilPairingBilin_apply, weilPairingBilin_apply]
    exact E.weilPairing_torsionGaloisAction M hM σ _ _
  rw [hσ, ← ZMod.natCast_zmod_val (χ : ZMod M), Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  rw [toMul_ofMul, toMul_nsmul]
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact Units.ext (modularCyclotomicCharacter.spec K
    ((frameWeil_primitive (E⁄K) b hM α₀).card_rootsOfUnity) σ.toRingEquiv
    (frameWeil (E⁄K) b hM α).toMul.property)

/-! ### Theorem 5.3(1). The geometric source of the good-prime label shift -/

variable (W' : WeierstrassCurve K) [W'.IsElliptic]
    (φ : TauCeti.Isogeny W.toAffine W'.toAffine)

/-- The map of M-torsion induced by an isogeny prime to M. The inverse uses
the dual isogeny and the inverse degree modulo M. -/
def primeToLevelEquiv (hp : Nat.Coprime φ.degree M) :
    AddSubgroup.torsionBy W.toAffine.Point (M : ℤ) ≃ₗ[ZMod M]
      AddSubgroup.torsionBy W'.toAffine.Point (M : ℤ) :=
  let p := ZMod.unitOfCoprime φ.degree hp
  let f := (Isogeny.Hom.ofIsogeny φ).torsionLinearMap M
  let g := (Isogeny.Hom.ofIsogeny φ.dual).torsionLinearMap M
  { f with
    invFun := fun y => ((p⁻¹ : (ZMod M)ˣ) : ZMod M) • g y
    left_inv := by
      intro x
      have hg : g (f x) = (p : ZMod M) • x := by
        apply Subtype.ext
        rw [ZMod.coe_unitOfCoprime, Nat.cast_smul_eq_nsmul]
        simp only [g, f, Isogeny.Hom.torsionLinearMap_apply, pointMap_dual_pointMap]
        rfl
      change ((p⁻¹ : (ZMod M)ˣ) : ZMod M) • g (f x) = x
      rw [hg, smul_smul, Units.inv_mul, one_smul]
    right_inv := by
      intro y
      have hf : f (g y) = (p : ZMod M) • y := by
        apply Subtype.ext
        rw [ZMod.coe_unitOfCoprime, Nat.cast_smul_eq_nsmul]
        simp only [g, f, Isogeny.Hom.torsionLinearMap_apply, pointMap_pointMap_dual]
        rfl
      change f (((p⁻¹ : (ZMod M)ˣ) : ZMod M) • g y) = y
      rw [map_smul, hf, smul_smul, Units.inv_mul, one_smul] }

/-- Transport the actual full structure along the isogeny. Its Weil value
is raised to the degree, before any identification with a unit label. -/
theorem exists_isogeny_frame (hM : (M : K) ≠ 0) (hp : Nat.Coprime φ.degree M)
    (α : fullFibre W b M) :
    ∃ β : fullFibre W' b M,
      (∀ z, torsionFrame W' b hM β z =
        (Isogeny.Hom.ofIsogeny φ).torsionLinearMap M (torsionFrame W b hM α z)) ∧
      frameWeil W' b hM β = (φ.degree : ZMod M) • frameWeil W b hM α := by
  obtain ⟨γ⟩ := fullFibre_nonempty W' b hM
  let e := (torsionFrame W b hM α).trans (primeToLevelEquiv W W' φ hp)
  let f := torsionFrame W' b hM γ
  obtain ⟨β, hβ⟩ := exists_frame_of_aut W' b hM γ (f.symm.trans e).toAddEquiv
  have ht (z) : torsionFrame W' b hM β z =
      (Isogeny.Hom.ofIsogeny φ).torsionLinearMap M (torsionFrame W b hM α z) := by
    rw [hβ]
    change e (f.symm (f z)) = e z
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨β, ht, ?_⟩
  unfold frameWeil
  rw [ht, ht, weilPairingBilin_apply, weilPairingBilin_apply, Nat.cast_smul_eq_nsmul]
  exact φ.weilPairing_eq_degree_nsmul_weilPairing M hM
    (Isogeny.Hom.torsionLinearMap_apply _ M _).symm
    (Isogeny.Hom.torsionLinearMap_apply _ M _).symm

/-- Use the same primitive root on both curves. The forward isogeny sends label
a to (deg φ) a. Reversing the correspondence gives the inverse shift. -/
theorem thm_5_3_isogeny_shift (hM : (M : K) ≠ 0) (hp : Nat.Coprime φ.degree M)
    (α₀ : fullFibre W b M) :
    ∃ β₀ : fullFibre W' b M, frameWeil W' b hM β₀ = frameWeil W b hM α₀ ∧
      ∀ α : fullFibre W b M, ∃ β : fullFibre W' b M,
        (∀ z, torsionFrame W' b hM β z =
          (Isogeny.Hom.ofIsogeny φ).torsionLinearMap M (torsionFrame W b hM α z)) ∧
        frameLabel W' b hM β₀ β = ZMod.unitOfCoprime φ.degree hp * frameLabel W b hM α₀ α := by
  let p := ZMod.unitOfCoprime φ.degree hp
  obtain ⟨γ, -, hγ⟩ := exists_isogeny_frame W b W' φ hM hp α₀
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) p⁻¹
  let β₀ := changeFrame W' b γ g
  have hβ₀ : frameWeil W' b hM β₀ = frameWeil W b hM α₀ := by
    unfold β₀
    rw [frameWeil_change, hg, hγ, smul_smul, ← ZMod.coe_unitOfCoprime _ hp,
      Units.inv_mul, one_smul]
  refine ⟨β₀, hβ₀, fun α => ?_⟩
  obtain ⟨β, ht, hβ⟩ := exists_isogeny_frame W b W' φ hM hp α
  refine ⟨β, ht, Units.ext (frameWeil_cancel W' b hM β₀ ?_)⟩
  rw [← frameWeil_label, hβ, hβ₀, Units.val_mul, ZMod.coe_unitOfCoprime, mul_smul,
    ← frameWeil_label]

end Geometric

/-! ## The analytic full-level quotient

Take the quotient of the upper half-plane times the space of ordered frames by
simultaneous integral change of basis. Reduction onto SL₂(Z/M) implies that
each determinant fibre is a single image of the connected upper half-plane.
The same computation applies to a dense compactification when the discrete
label map extends continuously. Identifying an algebraic model with this
analytic presentation is a separate comparison.
-/

section Analytic
open Matrix Matrix.SpecialLinearGroup CategoryTheory
open scoped MatrixGroups UpperHalfPlane
variable {M : ℕ}

/-- Reduction followed by the inclusion of determinant-one matrices. -/
def integralChange (M : ℕ) : SL(2, ℤ) →* GL (Fin 2) (ZMod M) :=
  toGL.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod M)))

theorem integralChange_ker (M : ℕ) :
    (integralChange M).ker = CongruenceSubgroup.Gamma M := by
  ext γ
  rw [MonoidHom.mem_ker, CongruenceSubgroup.Gamma_mem', integralChange, MonoidHom.comp_apply,
    ← map_one (toGL : SL(2, ZMod M) →* _), toGL_inj]

/-- Strong approximation identifies the actual integral change-of-basis orbits. -/
theorem same_det_iff_integral (g k : GL (Fin 2) (ZMod M)) :
    g.det = k.det ↔ ∃ γ : SL(2, ℤ), k = integralChange M γ * g := by
  constructor
  · intro h
    have hm : k * g⁻¹ ∈ (toGL : SL(2, ZMod M) →* _).range := by
      rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨u, hu⟩ := hm
    obtain ⟨γ, rfl⟩ := map_intCast_zmod_surjective u
    exact ⟨γ, by rw [integralChange, MonoidHom.comp_apply, hu, inv_mul_cancel_right]⟩
  · rintro ⟨γ, rfl⟩
    rw [map_mul, integralChange, MonoidHom.comp_apply, coeToGL_det, one_mul]

/-- Simultaneous change of the lattice and its level basis. -/
def principalRelation (M : ℕ) (x y : ℍ × GL (Fin 2) (ZMod M)) : Prop :=
  ∃ γ : SL(2, ℤ), y = (γ • x.1, integralChange M γ * x.2)

/-- The analytic presentation with all Weil labels. -/
abbrev principalY (M : ℕ) := Quot (principalRelation M)

def analyticLabel (M : ℕ) : principalY M → (ZMod M)ˣ :=
  Quot.lift (fun x => x.2.det) (by
    rintro x _ ⟨γ, rfl⟩
    exact (same_det_iff_integral _ _).mpr ⟨γ, rfl⟩)

theorem continuous_analyticLabel (M : ℕ) : Continuous (analyticLabel M) := by
  apply continuous_quot_lift
  exact (continuous_of_discreteTopology (f := fun g : GL (Fin 2) (ZMod M) => g.det)).comp
    continuous_snd

/-- A single copy of the half-plane covers the whole determinant fibre. -/
theorem analyticLabel_fibre (g : GL (Fin 2) (ZMod M)) :
    {x | analyticLabel M x = g.det} =
      Set.range (fun z : ℍ => Quot.mk (principalRelation M) (z, g)) := by
  ext x
  constructor
  · obtain ⟨⟨z, k⟩, rfl⟩ := Quot.mk_surjective x
    intro hx
    change k.det = g.det at hx
    obtain ⟨γ, hγ⟩ := (same_det_iff_integral k g).mp hx
    refine ⟨γ • z, Eq.symm (Quot.sound ?_)⟩
    exact ⟨γ, Prod.ext rfl hγ⟩
  · rintro ⟨z, rfl⟩
    rfl

variable {X : Type*} [TopologicalSpace X]

/-- The component computation survives a dense extension of the uniformization.
No assumption on the connectedness of any fibre of the extension is used. -/
theorem connected_analytic_fibre (j : principalY M → X) (hj : Continuous j)
    (hd : DenseRange j) (a : X → (ZMod M)ˣ) (ha : Continuous a)
    (he : ∀ x, a (j x) = analyticLabel M x) (u : (ZMod M)ˣ) :
    IsConnected {x | a x = u} := by
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) u
  let f := fun z : ℍ => j (Quot.mk (principalRelation M) (z, g))
  have hf : Continuous f := hj.comp (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))
  have hc : IsClosed {x | a x = g.det} := isClosed_eq ha continuous_const
  have hh : {x | a x = g.det} = closure (Set.range f) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hcl : IsClosed ({y | a y = g.det}ᶜ ∪ closure (Set.range f)) :=
        ((isOpen_discrete ({g.det} : Set (ZMod M)ˣ)).preimage ha).isClosed_compl.union
          isClosed_closure
      refine (hd.induction_on (p := fun y => y ∈ {y | a y = g.det}ᶜ ∪ closure (Set.range f))
        x hcl ?_).resolve_left (not_not.mpr hx)
      intro y
      by_cases hy : a (j y) = g.det
      · rw [he] at hy
        obtain ⟨z, rfl⟩ := (show y ∈ Set.range _ from (analyticLabel_fibre g) ▸
          (show y ∈ {y | analyticLabel M y = g.det} from hy))
        exact Or.inr (subset_closure ⟨z, rfl⟩)
      · exact Or.inl hy
    · apply closure_minimal _ hc
      rintro _ ⟨z, rfl⟩
      exact he _
  rw [hh]
  exact (isConnected_range hf).closure

/-- The discrete extension of the determinant labels indexes the connected
components bijectively. -/
def extensionComponents (j : principalY M → X) (hj : Continuous j)
    (hd : DenseRange j) (a : X → (ZMod M)ˣ) (ha : Continuous a)
    (he : ∀ x, a (j x) = analyticLabel M x) : ConnectedComponents X ≃ (ZMod M)ˣ :=
  Equiv.ofBijective (Quotient.lift (s := connectedComponentSetoid X) a (by
    intro x y h
    have hxy := connectedComponent_eq_iff_mem.mp (show connectedComponent x =
      connectedComponent y from h)
    have hm := ha.image_connectedComponent_subset y ⟨x, hxy, rfl⟩
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at hm)) (by
    constructor
    · intro p q
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
      intro hxy
      exact ConnectedComponents.coe_eq_coe'.mpr
        ((connected_analytic_fibre j hj hd a ha he (a y)).2.subset_connectedComponent
          (show y ∈ {x | a x = a y} from rfl) (show x ∈ {x | a x = a y} from hxy))
    · intro u
      obtain ⟨x, hx⟩ := (connected_analytic_fibre j hj hd a ha he u).1
      exact ⟨ConnectedComponents.mk x, hx⟩)

/-- The analytic principal-level quotient has one component for every unit. -/
def analyticComponents (M : ℕ) : ConnectedComponents (principalY M) ≃ (ZMod M)ˣ :=
  extensionComponents id continuous_id denseRange_id (analyticLabel M) (continuous_analyticLabel M)
    (fun _ => rfl)

theorem analyticComponents_mk (z : ℍ) (g : GL (Fin 2) (ZMod M)) :
    analyticComponents M (ConnectedComponents.mk (Quot.mk (principalRelation M) (z, g))) =
      g.det := rfl

/-- The determinant computed on a representative is exactly the exponent of
the primitive Weil root under the corresponding change of geometric level. -/
theorem analyticComponents_weil {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] [NeZero M] (hM : (M : K) ≠ 0)
    {B : AlgebraicGeometry.Scheme} (b : AlgebraicGeometry.Spec (.of K) ⟶ B)
    (α : fullFibre W b M) (z : ℍ) (g : GL (Fin 2) (ZMod M)) :
    frameWeil W b hM (changeFrame W b α g) =
    (analyticComponents M (ConnectedComponents.mk (Quot.mk (principalRelation M) (z, g))) :
      ZMod M) • frameWeil W b hM α := by
  rw [analyticComponents_mk, frameWeil_change]

end Analytic

end NonPeriodsDeep
