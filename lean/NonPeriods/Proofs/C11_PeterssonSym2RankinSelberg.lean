-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.Tactic.LinearCombination
public import NonPeriods.Proofs.C10_DeltaAndCriticalLValues

@[expose] public section

open scoped BigOperators

namespace NonPeriods

namespace PeterssonPeriods

open CriticalPeriods

/-- Specialize one variable in each disjoint pair to one and keep the other as a fresh
indeterminate. This gives a left inverse at the level of the polynomial generators. -/
theorem products_independent (K : Type*) [Field K] (r : ℕ) :
    AlgebraicIndependent K
      (Fin.cons (MvPolynomial.X (R := K) (none : Option (Fin r × Fin 3)))
        (fun i : Fin r =>
          MvPolynomial.X (R := K) (some (i, (0 : Fin 3))) *
          MvPolynomial.X (R := K) (some (i, (1 : Fin 3))))) := by
  let f : Option (Fin r × Fin 3) → MvPolynomial (Fin (r + 1)) K
    | none => MvPolynomial.X 0
    | some (i, j) => if j = 0 then MvPolynomial.X i.succ else 1
  apply AlgebraicIndependent.of_comp (MvPolynomial.aeval f)
  convert MvPolynomial.algebraicIndependent_X (Fin (r + 1)) K using 1
  funext j
  cases j using Fin.cases with
  | zero => simp [f]
  | succ i => simp [f]

variable {k : Subfield ℂ} {env : PeriodEnv k} {r : ℕ} {d : Fin r → ℕ} {A : Fin r → Mat2 ℂ}

/-- Cancelling the Tate denominator leaves just a nonzero scalar in the base field. -/
theorem rescale (hi : Complex.I ∈ k) (n : ℕ) (c : k) (hc : c ≠ 0) (z : ℂ) :
    ∃ a : k, a ≠ 0 ∧ (2 * (Real.pi : ℂ)) ^ n * ((c : ℂ) * tPi ^ (-(n : ℤ)) * z) =
      (a : ℂ) * z := by
  let u : k := ⟨Complex.I, hi⟩
  have hu : u ≠ 0 := fun h => Complex.I_ne_zero (congrArg Subtype.val h)
  refine ⟨c * (u ^ n)⁻¹, mul_ne_zero hc (inv_ne_zero (pow_ne_zero n hu)), ?_⟩
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [Subfield.coe_mul, Subfield.coe_inv, zpow_neg, zpow_natCast]
  change _ = (c : ℂ) * (Complex.I ^ n)⁻¹ * z
  rw [tPi, mul_pow _ Complex.I, mul_inv]
  have hcancel : (2 * (Real.pi : ℂ)) ^ n * ((2 * (Real.pi : ℂ)) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hpi)
  linear_combination (c : ℂ) * (Complex.I ^ n)⁻¹ * z * hcancel

theorem norm_degree (orbit : OrbitDescentData k env d A) (i : Fin r)
    (norm : RealCoeffPeterssonData k (d i) (A i)) (hi : Complex.I ∈ k) :
    norm.petersson ∉ env.P ∧
      (2 * (Real.pi : ℂ)) ^ (2 * d i) * norm.petersson ∈ env.P ∧
      env.degWan ((2 * (Real.pi : ℂ)) ^ (2 * d i) * norm.petersson) = 1 + 2 * d i := by
  let z := A i 0 0 * A i 1 0
  let S := modularExtRing k A
  have hz : z ∈ S := S.mul_mem (entry_mem k A i 0 0) (entry_mem k A i 1 0)
  obtain ⟨c, hc, hpet⟩ := norm.petersson_rel
  have hrel : norm.petersson = (c : ℂ) * tPi ^ (-((2 * d i : ℕ) : ℤ)) * z := by
    push_cast
    exact hpet
  constructor
  · rw [hrel, mul_assoc]
    refine negative_weight orbit.pw (w := ⟨-((2 * d i : ℕ) : ℤ), Pi.single i 2⟩)
      (z := (c : ℂ) * (tPi ^ (-((2 * d i : ℕ) : ℤ)) * z)) (S.mul_mem (S.algebraMap_mem c)
      (S.mul_mem (inv_pow_mem k A (2 * d i)) hz)) ?_ ?_
    · rw [orbit.pw.occurring_smul hc]
      exact orbit.pw.occurring_sym2_col i _
    · have hd := orbit.pw.hd i
      simp
      omega
  · obtain ⟨a, ha, he⟩ := rescale hi (2 * d i) c hc z
    rw [hrel, he, Nat.add_comm 1]
    apply degree orbit.pw (z := (a : ℂ) * z) i 2 (S.mul_mem (S.algebraMap_mem a) hz)
    rw [orbit.pw.occurring_smul ha]
    simpa [z] using orbit.pw.occurring_sym2_col i 0

/-- Keeping π while multiplying each remaining generator by an invertible element of
the base field times an integral power of π preserves the generated field. -/
theorem scale_independent {x y : Fin r → ℂ}
    (hx : AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) x))
    (h : ∀ i, ∃ (c : k) (e : ℤ), c ≠ 0 ∧ y i = (c : ℂ) * (Real.pi : ℂ) ^ e * x i) :
    AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) y) := by
  let X : Fin (r + 1) → ℂ := Fin.cons (Real.pi : ℂ) x
  let Y : Fin (r + 1) → ℂ := Fin.cons (Real.pi : ℂ) y
  have hmem (F : IntermediateField k ℂ) (hp : (Real.pi : ℂ) ∈ F) (j : Fin (r + 1)) :
      Y j ∈ F ↔ X j ∈ F := by
    cases j using Fin.cases with
    | zero => simp [X, Y]
    | succ i =>
      obtain ⟨c, e, hc, he⟩ := h i
      simp only [X, Y, Fin.cons_succ, he]
      exact scaled_iff F hp (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hc e
  have hsub (v : Fin (r + 1) → ℂ) (j) :
      v j ∈ IntermediateField.adjoin k (Set.range v) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have heq : IntermediateField.adjoin k (Set.range Y) =
      IntermediateField.adjoin k (Set.range X) := by
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;>
      apply Set.range_subset_iff.mpr
    · exact fun j => (hmem _ (hsub X 0) j).mpr (hsub X j)
    · exact fun j => (hmem _ (hsub Y 0) j).mp (hsub Y j)
  apply (ModularGenerators.independent_iff Y).mpr
  rw [heq]
  exact (ModularGenerators.independent_iff X).mp hx

theorem select_independent {q : ℕ} {x : Fin r → ℂ} (dom : Fin q ↪ Fin r)
    (hx : AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) x)) :
    AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) (fun j => x (dom j))) := by
  let f : Fin (q + 1) → Fin (r + 1) := Fin.cons 0 (fun j => (dom j).succ)
  have hf : Function.Injective f := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [f]
    intro h
    exact (Fin.succ_ne_zero _ h.symm).elim
  have he : Fin.cons (Real.pi : ℂ) (fun j => x (dom j)) =
      (Fin.cons (Real.pi : ℂ) x : Fin (r + 1) → ℂ) ∘ f := by
    funext j
    cases j using Fin.cases <;> simp [f]
  rw [he]
  exact hx.comp f hf

/-- Corollary 5.6(2), first assertion, from the same dimension and normalization inputs.
Adjoin π and, per block, the norm, the first period and the first quasi-period. The norm
recovers the second period and the determinant recovers the second quasi-period. The
number of generators equals the transcendence degree, so each subfamily is independent. -/
theorem independent (gpc : ModularGPCData k r d A)
    (norms : ∀ i : Fin r, RealCoeffPeterssonData k (d i) (A i)) (hi : Complex.I ∈ k) :
    AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) (fun i => (norms i).petersson)) := by
  let x : Option (Fin r × Fin 3) → ℂ
    | none => Real.pi
    | some (i, j) => ![(norms i).petersson, A i 0 0, A i 0 1] j
  let F := IntermediateField.adjoin k (Set.range x)
  have hx (i) : x i ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have ht := (t_iff_pi F hi).mpr (hx none)
  have hle : modularField k A ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | ⟨i, p, q, rfl⟩)
    · exact ht
    · have ha : A i 0 0 ∈ F := hx (some (i, 1))
      have hne := left_ne_zero_of_mul (norms i).omega_prod_ne_zero
      have hp : (norms i).petersson ∈ F := hx (some (i, 0))
      obtain ⟨_, hc, hrel⟩ := (norms i).petersson_rel
      rw [hrel] at hp
      have hprod := (scaled_iff F ht t_ne hc _).mp hp
      have hb : A i 1 0 ∈ F := by
        simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using F.mul_mem (F.inv_mem ha) hprod
      exact ModularGenerators.matrix_entries F (A i)
        (by rw [gpc.det_eq]; exact F.toSubalgebra.pow_mem ht (d i))
        (hx (some (i, 2))) hb (by rw [ite_eq_right hne]; exact ha) p q
  have hfull : AlgebraicIndependent k x := by
    apply (ModularGenerators.independent_iff x).mpr
    refine le_antisymm (ModularGenerators.trdeg_le k x) ?_
    apply le_trans _ (trdeg_le_of_injective (IntermediateField.inclusion hle)
      (IntermediateField.inclusion hle).injective)
    rw [(c09_full_monodromy_and_modular_gpc_proved.2.2 k r d A gpc).2.2]
    simp [Cardinal.mk_fintype, add_comm, mul_comm]
  let f : Fin (r + 1) → Option (Fin r × Fin 3) := Fin.cons none (fun i => some (i, 0))
  have hf : Function.Injective f := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [f]
  have he : Fin.cons (Real.pi : ℂ) (fun i => (norms i).petersson) = x ∘ f := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]
  exact hfull.comp f hf

end PeterssonPeriods

open PeterssonPeriods

/-- Row symmetry, polynomial independence, the weight calculation for Petersson norms,
and transfer along the two specified families of critical-value identities. -/
theorem c11_petersson_sym2_and_rankin_selberg_proved :
    (∀ B : Mat2 ℂ,
      let B' : Mat2 ℂ := Matrix.of (fun r c => B (1 - r) c)
      B' 0 0 * B' 1 0 = B 0 0 * B 1 0 ∧ Matrix.det B' = - Matrix.det B) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (r : ℕ),
      AlgebraicIndependent K
        (Fin.cons (MvPolynomial.X (R := K) (none : Option (Fin r × Fin 3)))
          (fun i : Fin r =>
            MvPolynomial.X (R := K) (some (i, (0 : Fin 3))) *
            MvPolynomial.X (R := K) (some (i, (1 : Fin 3)))))) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (r : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
      (_orbit : OrbitDescentData k env d A)
      (norms : ∀ i : Fin r, RealCoeffPeterssonData k (d i) (A i)),
      Complex.I ∈ k →
      ∀ i : Fin r,
        (norms i).petersson ∉ env.P ∧
        ((2 * (Real.pi : ℂ)) ^ (2 * d i) * (norms i).petersson ∈ env.P) ∧
        env.degWan ((2 * (Real.pi : ℂ)) ^ (2 * d i) * (norms i).petersson) = 1 + 2 * d i) ∧
    (∀ (k : Subfield ℂ) (r q : ℕ) (pet sym2 : Fin r → ℂ) (rs : Fin q → ℂ)
      (dom : Fin q ↪ Fin r),
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) pet) →
      (∀ i : Fin r, ∃ (c : k) (e : ℤ), c ≠ 0 ∧ sym2 i = (c : ℂ) * (Real.pi : ℂ) ^ e * pet i) →
      (∀ j : Fin q, ∃ (c : k) (e : ℤ), c ≠ 0 ∧
        rs j = (c : ℂ) * (Real.pi : ℂ) ^ e * pet (dom j)) →
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) sym2) ∧
      AlgebraicIndependent k (Fin.cons (Real.pi : ℂ) rs)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B
    dsimp only
    simp only [Matrix.det_fin_two, Matrix.of_apply, sub_zero, sub_self]
    constructor <;> ring
  · intro K _ _ r
    exact products_independent K r
  · intro k env r d A orbit norms hi i
    exact norm_degree orbit i (norms i) hi
  · intro k r q pet sym2 rs dom hp hs hr
    exact ⟨scale_independent hp hs, scale_independent (select_independent dom hp) hr⟩

end NonPeriods

end
