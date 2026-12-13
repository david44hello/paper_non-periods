-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# C12 (Lemma 6.1, Theorem 6.2 & Theorem 4(1)): Hodge-Tensor Normality & Full Mumford–Tate

Proves `c12_hodge_tensor_normality_and_full_mt_proved`:
1. Pointwise stabilizer normality under any subgroup preserving a subset `W`.
2. Any non-scalar matrix in `GL₂(K)` over a field `K` fails to commute with a
   unit-determinant shear matrix in `SL₂(K)`.
3. Normal-subgroup rigidity on `ModularGroupH K d`: any subgroup containing `SL2Prod K r`
   and surjecting onto `Kˣ` via `sProj K d` equals `⊤`.
-/

@[expose] public section

namespace NonPeriods

private def shearUpper (K : Type*) [Field K] : GL2 K :=
  let U : Mat2 K := Matrix.of ![![1, 1], ![0, 1]]
  let V : Mat2 K := Matrix.of ![![1, -1], ![0, 1]]
  { val := U
    inv := V
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] }

private def shearLower (K : Type*) [Field K] : GL2 K :=
  let U : Mat2 K := Matrix.of ![![1, 0], ![1, 1]]
  let V : Mat2 K := Matrix.of ![![1, 0], ![-1, 1]]
  { val := U
    inv := V
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] }

private lemma det_shearUpper (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup.det (shearUpper K) = 1 := by
  ext
  simp [Matrix.GeneralLinearGroup.det, shearUpper, Matrix.det_fin_two]

private lemma det_shearLower (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup.det (shearLower K) = 1 := by
  ext
  simp [Matrix.GeneralLinearGroup.det, shearLower, Matrix.det_fin_two]

private lemma mul_comm_of_commutator_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : a * b = b * a := by
  have h1 : a * b * a⁻¹ = b := eq_of_mul_inv_eq_one h
  exact eq_mul_of_mul_inv_eq h1

/-- **C12 (Lemma 6.1, Theorem 6.2 & Theorem 4(1) — Hodge-Tensor Normality & Full Mumford–Tate):**
(1) Pure Lemma 6.1 core: if `G : Subgroup Γ` preserves a subset `W : Set T` under a
    group action `MulAction Γ T`, then `G` normalizes the pointwise stabilizer of `W`.
(2) Pure non-central `GL₂` commutator core: for any non-scalar matrix `M : GL2 K` over a
    field `K`, there exists a unit-determinant matrix `S : GL2 K` (`det S = 1`) such that
    `M * S * M⁻¹ * S⁻¹ ≠ 1`.
(3) Pure normal-subgroup rigidity on `ModularGroupH K d`: if `N : Subgroup (ModularGroupH K d)`
    contains `SL2Prod K r` (as a subgroup of `ModularGroupH K d`) and surjects onto `Kˣ`
    via `sProj K d`, then `N = ⊤`. -/
theorem c12_hodge_tensor_normality_and_full_mt_proved :
    (∀ (Γ T : Type*) [Group Γ] [MulAction Γ T] (G : Subgroup Γ) (W : Set T),
      (∀ g ∈ G, ∀ v ∈ W, g • v ∈ W) →
      ∀ g ∈ G, ∀ m ∈ pointwiseStabilizer W, g * m * g⁻¹ ∈ pointwiseStabilizer W) ∧
    (∀ (K : Type*) [Field K] (M : GL2 K),
      (¬ ∃ c : K, M.1 = c • (1 : Mat2 K)) →
      ∃ S : GL2 K, Matrix.GeneralLinearGroup.det S = 1 ∧ M * S * M⁻¹ * S⁻¹ ≠ 1) ∧
    (∀ (K : Type*) [Field K] (r : ℕ) (d : Fin r → ℕ) (N : Subgroup (ModularGroupH K d)),
      (∀ p : ModularGroupH K d, p.1 ∈ SL2Prod K r → p ∈ N) →
      (∀ s : Kˣ, ∃ p ∈ N, sProj K d p = s) →
      N = ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ T _ _ G W hW g hg m hm v hv
    have hg_inv_v : g⁻¹ • v ∈ W := hW g⁻¹ (G.inv_mem hg) v hv
    have hm_fix : m • (g⁻¹ • v) = g⁻¹ • v := hm (g⁻¹ • v) hg_inv_v
    rw [mul_assoc, mul_smul, mul_smul, hm_fix, smul_inv_smul]
  · intro K _ M h_nonscalar
    by_contra h_all
    have hU : M * shearUpper K * M⁻¹ * (shearUpper K)⁻¹ = 1 := by
      by_contra hne
      exact h_all ⟨shearUpper K, det_shearUpper K, hne⟩
    have hL : M * shearLower K * M⁻¹ * (shearLower K)⁻¹ = 1 := by
      by_contra hne
      exact h_all ⟨shearLower K, det_shearLower K, hne⟩
    have hU_comm : M.1 * (shearUpper K).1 = (shearUpper K).1 * M.1 :=
      congrArg Units.val (mul_comm_of_commutator_eq_one hU)
    have hL_comm : M.1 * (shearLower K).1 = (shearLower K).1 * M.1 :=
      congrArg Units.val (mul_comm_of_commutator_eq_one hL)
    have h10 : M.1 1 0 = 0 := by
      have h00 := congrFun (congrFun hU_comm 0) 0
      simp only [shearUpper, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, one_mul] at h00
      have : M.1 0 0 + 0 = M.1 0 0 + M.1 1 0 := by simpa using h00
      exact (add_left_cancel this).symm
    have hdiag : M.1 0 0 = M.1 1 1 := by
      have h01 := congrFun (congrFun hU_comm 0) 1
      simp only [shearUpper, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h01
      have : M.1 0 0 + M.1 0 1 = M.1 1 1 + M.1 0 1 := by
        rw [add_comm (M.1 1 1)]; exact h01
      exact add_right_cancel this
    have h01 : M.1 0 1 = 0 := by
      have h00 := congrFun (congrFun hL_comm 0) 0
      simp only [shearLower, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, add_zero, one_mul,
        zero_mul] at h00
      have : M.1 0 0 + M.1 0 1 = M.1 0 0 + 0 := by simpa using h00
      exact add_left_cancel this
    apply h_nonscalar
    refine ⟨M.1 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]
  · intro K _ r d N hSL hSurj
    rw [eq_top_iff]
    intro x _
    rcases hSurj (sProj K d x) with ⟨p, hpN, hps⟩
    let q : ModularGroupH K d := x * p⁻¹
    have hq_sl : q.1 ∈ SL2Prod K r := by
      have hq1 : q.1.1 = 1 := by
        change x.1.1 * (p.1.1)⁻¹ = 1
        have hpx : p.1.1 = x.1.1 := hps
        rw [hpx, mul_inv_cancel]
      refine ⟨hq1, fun i => ?_⟩
      have hdet : Matrix.GeneralLinearGroup.det (q.1.2 i) = q.1.1 ^ (d i) := q.2 i
      rw [hdet, hq1, one_pow]
    have hqN : q ∈ N := hSL q hq_sl
    have hx_eq : x = q * p := by
      dsimp only [q]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hx_eq]
    exact N.mul_mem hqN hpN

end NonPeriods

end
