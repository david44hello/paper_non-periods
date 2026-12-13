-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriodsDeep.TauCetiLemma32And62
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational orbit descent and the normality of the Hodge stabilizer

We use a rational affine group of finite type. A tensor with coefficients
in its coordinate ring is tested at every complex point. If all values lie
in a complex subspace, the tensor already has its vector coefficients in
the rational part of the subspace. This also applies to the coaction on
each tensor word separately. No density of rational points is required.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep

open TauCeti TauCeti.CommHopfAlgCat TensorProduct
open scoped TensorProduct MatrixGroups

variable {T : Type*} [AddCommGroup T] [Module ℚ T]

/-- Rational Betti vectors passing the pulled-back filtration test. -/
def rationalPart (F : Submodule ℂ (ℂ ⊗[ℚ] T)) : Submodule ℚ T :=
  (F.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ T 1)

theorem rationalPart_le (F : Submodule ℂ (ℂ ⊗[ℚ] T)) :
    (rationalPart F).baseChange ℂ ≤ F := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact hv

variable {H : CommHopfAlgCat.{0} ℚ} [Algebra.FiniteType ℚ H]

/-- Pulling a functional on the complexified vector space through a tensor
produces a regular function on the complexified group. -/
private def coefficientTest (φ : Module.Dual ℂ (ℂ ⊗[ℚ] T)) :
    H ⊗[ℚ] T →ₗ[ℚ] ℂ ⊗[ℚ] H :=
  (TensorProduct.comm ℚ H ℂ).toLinearMap.comp
    (LinearMap.lTensor H ((φ.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ T 1)))

omit [Algebra.FiniteType ℚ H] in
private theorem coefficientTest_apply (φ : Module.Dual ℂ (ℂ ⊗[ℚ] T)) (z : H ⊗[ℚ] T)
    (g : ℂ ⊗[ℚ] H →ₐ[ℂ] ℂ) :
    g (coefficientTest φ z) =
    φ ((((g.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight).toLinearMap.rTensor T) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul h t =>
    simp only [coefficientTest, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.coe_restrictScalars, TensorProduct.mk_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
    change g (φ (1 ⊗ₜ[ℚ] t) ⊗ₜ[ℚ] h) = φ (g (1 ⊗ₜ[ℚ] h) ⊗ₜ[ℚ] t)
    rw [show g (1 ⊗ₜ[ℚ] h) ⊗ₜ[ℚ] t =
        g (1 ⊗ₜ[ℚ] h) • ((1 : ℂ) ⊗ₜ[ℚ] t) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, mul_comm]
    rw [show φ (1 ⊗ₜ[ℚ] t) ⊗ₜ[ℚ] h =
        φ (1 ⊗ₜ[ℚ] t) • ((1 : ℂ) ⊗ₜ[ℚ] h) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]

omit [Algebra.FiniteType ℚ H] in
private theorem coefficientTest_slice (φ : Module.Dual ℂ (ℂ ⊗[ℚ] T)) (z : H ⊗[ℚ] T)
    (l : Module.Dual ℚ H) :
    φ (1 ⊗ₜ[ℚ] TensorProduct.lid ℚ T (l.rTensor T z)) =
      TensorProduct.rid ℚ ℂ (l.lTensor ℂ (coefficientTest φ z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul h t =>
    simp [coefficientTest, TensorProduct.smul_tmul',
      Algebra.smul_def]
    rw [show (l h : ℂ) ⊗ₜ[ℚ] t = (l h : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] t) by
      rw [smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private theorem rational_slices (F : Submodule ℂ (ℂ ⊗[ℚ] T)) (z : H ⊗[ℚ] T)
    (hz : ∀ g : H →ₐ[ℚ] ℂ, g.toLinearMap.rTensor T z ∈ F) (l : Module.Dual ℚ H) :
    TensorProduct.lid ℚ T (l.rTensor T z) ∈ rationalPart F := by
  change 1 ⊗ₜ[ℚ] TensorProduct.lid ℚ T (l.rTensor T z) ∈ F
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := F), Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hzero : coefficientTest φ z = 0 := by
    let : IsReduced (ℂ ⊗[ℚ] H) := HopfAlgebra.isReduced_of_charZero ℂ
      (CommHopfAlgCat.baseChange (K := ℂ) H)
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℂ) (K := ℂ)
    intro g
    rw [map_zero, coefficientTest_apply]
    exact (Submodule.mem_dualAnnihilator _).mp hφ _ (hz _)
  rw [coefficientTest_slice, hzero, map_zero, map_zero]

/-- The tensor already lies in the scalar extension of the rational part.
Here the scalar algebra is the full coordinate ring. -/
theorem tensor_rational_descent (F : Submodule ℂ (ℂ ⊗[ℚ] T)) (z : H ⊗[ℚ] T)
    (hz : ∀ g : H →ₐ[ℚ] ℂ, g.toLinearMap.rTensor T z ∈ F) :
    z ∈ (rationalPart F).baseChange H := by
  let W := rationalPart F
  change z ∈ LinearMap.range (W.subtype.baseChange H)
  change z ∈ LinearMap.range (W.subtype.lTensor H)
  rw [← lTensor_mkQ, LinearMap.mem_ker]
  apply TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun l : Module.Dual ℚ H => l) (fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ x).mp hx)
  intro l
  apply (TensorProduct.lid ℚ (T ⧸ W)).injective
  rw [map_zero]
  have he (y : H ⊗[ℚ] T) :
      TensorProduct.lid ℚ (T ⧸ W) (l.rTensor _ (W.mkQ.lTensor H y)) =
        W.mkQ (TensorProduct.lid ℚ T (l.rTensor _ y)) := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  rw [he]
  exact (Submodule.Quotient.mk_eq_zero W).mpr (rational_slices F z hz l)

/-- The orbit condition already gives membership in the base change of
the rational part, with no separately supplied evaluation hypotheses. -/
theorem orbit_mem_rationalPart [Comodule ℚ H T] (v : T)
    (F : Submodule ℂ (ℂ ⊗[ℚ] T))
    (horbit : ∀ g : H →ₐ[ℚ] ℂ, Comodule.endOfPoint T g (1 ⊗ₜ[ℚ] v) ∈ F)
    (g : H →ₐ[ℚ] ℂ) :
    Comodule.endOfPoint T g (1 ⊗ₜ[ℚ] v) ∈ (rationalPart F).baseChange ℂ := by
  let z := TensorProduct.comm ℚ T H (Comodule.coact (R := ℚ) (C := H) v)
  have he (u : H →ₐ[ℚ] ℂ) : Comodule.endOfPoint T u (1 ⊗ₜ[ℚ] v) =
      u.toLinearMap.rTensor T z := by
    rw [Comodule.endOfPoint_tmul, one_smul]
    unfold z
    generalize Comodule.coact (R := ℚ) (C := H) v = x
    induction x using TensorProduct.inductionOn with
    | tmul => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hz := tensor_rational_descent F z (fun u => he u ▸ horbit u)
  rw [he]
  clear he
  clear_value z
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rw [TensorProduct.mk_apply, LinearMap.rTensor_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ ht
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h (y : H ⊗[ℚ] T) :
        g.toLinearMap.rTensor T (a • y) = g a • g.toLinearMap.rTensor T y := by
      induction y using TensorProduct.inductionOn with
      | add r s hr hs => simp only [smul_add, map_add, hr, hs]
      | tmul b t => simp [TensorProduct.smul_tmul']
    rw [h]
    exact Submodule.smul_mem _ _ hx

/-- Unconditional descent of the complex orbit span of any rational vector
in a rational comodule of a finite-type affine group. -/
theorem lemma_6_1_rational_orbit_span [Comodule ℚ H T] (v : T) :
    let S := Submodule.span ℂ (Set.range fun g : H →ₐ[ℚ] ℂ =>
      Comodule.endOfPoint T g (1 ⊗ₜ[ℚ] v))
    S = (rationalPart S).baseChange ℂ := by
  intro S
  refine le_antisymm (Submodule.span_le.mpr ?_) (rationalPart_le S)
  rintro _ ⟨g, rfl⟩
  exact orbit_mem_rationalPart v S (fun u => Submodule.subset_span ⟨u, rfl⟩) g

/-- Normality of a rational closed subgroup can be tested on complex
points. Apply separation to the group times the closed subgroup. -/
theorem normal_over_rat_of_complex_points (I : HopfIdeal ℚ H)
    (hn : (quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ)).Normal) :
    I.IsNormal := by
  rw [HopfIdeal.isNormal_iff_conjugation_mem]
  intro x hx
  let Q := quotient H I
  let : Algebra.FiniteType ℚ (H ⊗[ℚ] Q) :=
    Algebra.FiniteType.trans (R := ℚ) (S := H) (A := H ⊗[ℚ] Q) inferInstance inferInstance
  let : IsReduced (H ⊗[ℚ] Q) := HopfAlgebra.isReduced_of_charZero ℚ (H ⊗[ℚ] Q)
  let test := Algebra.TensorProduct.map (AlgHom.id ℚ H) (Ideal.Quotient.mkₐ ℚ I.toIdeal)
  rw [← HopfIdeal.ker_tensorProduct_map_id_quotient, RingHom.mem_ker]
  change test _ = 0
  apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ)
  intro ψ
  let a : WithConv (H →ₐ[ℚ] ℂ) := WithConv.toConv ((ψ.comp test).comp Algebra.TensorProduct.includeLeft)
  let b : WithConv (H →ₐ[ℚ] ℂ) := WithConv.toConv ((ψ.comp test).comp Algebra.TensorProduct.includeRight)
  have hb : b ∈ quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ) := by
    rw [mem_quotientPointsSubgroup_iff]
    intro y hy
    simp [b, test, Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hy)]
  rw [map_zero]
  exact (AlgHom.congr_fun (HopfAlgebra.comp_conjugationAlgHom (ψ.comp test)) x).trans
    ((mem_quotientPointsSubgroup_iff H I _ _).mp (hn.conj_mem b hb a) x hx)

/-- Lemma 6.1 in Betti coordinates. Rational tensors passing each filtration
test cut out the subgroup. The orbit theorem must preserve the tests on
those rational tensors. Stability of their complex spans follows by descent. -/
theorem lemma_6_1_normal_of_filtration (I : HopfIdeal ℚ H)
    {ι : Type*} (V : ι → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] [∀ i, Comodule ℚ H (V i)]
    (F : ∀ i, Submodule ℂ (ℂ ⊗[ℚ] V i))
    (stab : ∀ n : WithConv (H →ₐ[ℚ] ℂ), n ∈ quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ) ↔
      ∀ i, ∀ v ∈ rationalPart (F i),
        Comodule.endOfPoint (V i) n.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v)
    (horbit : ∀ (g : H →ₐ[ℚ] ℂ) i, ∀ v ∈ rationalPart (F i),
      Comodule.endOfPoint (V i) g (1 ⊗ₜ[ℚ] v) ∈ F i) :
    I.IsNormal := by
  apply normal_over_rat_of_complex_points
  constructor
  intro n hn g
  apply (stab _).mpr
  intro i v hv
  let ρ := Comodule.pointsRepresentation (R := ℚ) (H := H) (A := ℂ) (V i)
  have hρ (x : WithConv (H →ₐ[ℚ] ℂ)) : ρ x = Comodule.endOfPoint (V i) x.ofConv :=
    Comodule.pointsRepresentation_apply _ _
  have fixed (z : ℂ ⊗[ℚ] V i) (hz : z ∈ (rationalPart (F i)).baseChange ℂ) : ρ n z = z := by
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rw [hρ]
      exact (stab n).mp hn i w hw
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  have h : ρ n (ρ g⁻¹ (1 ⊗ₜ[ℚ] v)) = ρ g⁻¹ (1 ⊗ₜ[ℚ] v) := by
    apply fixed
    rw [hρ]
    exact orbit_mem_rationalPart v (F i) (fun u => horbit u i v hv) (g⁻¹).ofConv
  rw [← hρ]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Theorem 6.2 in the same rational coordinates. The block assumptions
are on complex points only. The Hodge cocharacter has Tate weight one.
Normality, containment of the derived blocks and equality of the rational
group schemes are all conclusions. -/
theorem thm_6_2_over_rat (I : HopfIdeal ℚ H)
    {ι : Type*} (V : ι → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] [∀ i, Comodule ℚ H (V i)]
    (F : ∀ i, Submodule ℂ (ℂ ⊗[ℚ] V i))
    (stab : ∀ n : WithConv (H →ₐ[ℚ] ℂ), n ∈ quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ) ↔
      ∀ i, ∀ v ∈ rationalPart (F i),
        Comodule.endOfPoint (V i) n.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v)
    (horbit : ∀ (g : H →ₐ[ℚ] ℂ) i, ∀ v ∈ rationalPart (F i),
      Comodule.endOfPoint (V i) g (1 ⊗ₜ[ℚ] v) ∈ F i)
    {r : ℕ} (block : Fin r → SL(2, ℂ) →* WithConv (H →ₐ[ℚ] ℂ))
    (hnormal : ∀ i, (block i).range.Normal)
    (noncentral : ∀ i, ⁅(block i).range, quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ)⁆ ≠ ⊥)
    (s : WithConv (H →ₐ[ℚ] ℂ) →* ℂˣ) (hker : s.ker ≤ ⨆ i, (block i).range)
    (μ : ℂˣ →* WithConv (H →ₐ[ℚ] ℂ))
    (hμ : ∀ z, μ z ∈ quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ))
    (hs : ∀ z, s (μ z) = z) :
    I = ⊥ ∧ ∀ A : CommAlgCat.{0} ℚ, quotientPointsSubgroup H I A = ⊤ := by
  have hn := lemma_6_1_normal_of_filtration I V F stab horbit
  let M : Subgroup (WithConv (H →ₐ[ℚ] ℂ)) := quotientPointsSubgroup H I (CommAlgCat.of ℚ ℂ)
  let : M.Normal := quotientPointsSubgroup_normal H I hn _
  have hk : s.ker ≤ M := by
    refine hker.trans (iSup_le fun i => ?_)
    let : (block i).range.Normal := hnormal i
    exact contains_sl2_block M (block i) (noncentral i)
  have hall (x : WithConv (H →ₐ[ℚ] ℂ)) : x ∈ M := by
    have hy : x * (μ (s x))⁻¹ ∈ s.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
    simpa using M.mul_mem (hk hy) (hμ (s x))
  have hi : I = ⊥ := by
    let : IsReduced H := HopfAlgebra.isReduced_of_charZero ℚ H
    refine eq_bot_iff.mpr ?_
    intro x hx
    apply HopfIdeal.mem_bot.mpr
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ)
    intro φ
    rw [map_zero]
    exact (mem_quotientPointsSubgroup_iff H I _ _).mp (hall (WithConv.toConv φ)) x hx
  exact ⟨hi, fun A => by rw [hi, quotientPointsSubgroup_bot]⟩

end NonPeriodsDeep

end

end
