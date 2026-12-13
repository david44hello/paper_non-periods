-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# C07 — Strict Infinite-Transcendence Growth of the Period Field Tower

Proves the `SL₂` rigidity core and tower reduction for Theorem 3 and Theorem 4.6:
1. Pure `SL₂(ℂ)` finite-order fixed-line lemma: any matrix `M : Mat2 ℂ` with `det M = 1`,
   `M ^ n = 1` (`1 ≤ n`), and a nonzero fixed vector `M *ᵥ v = v` (`v ≠ 0`) equals `1`.
2. Theorem 3 / Theorem 4.6: for every `m ≥ 2` with `TowerNewformSupply k env m` and
   `env.towerField (m - 1) ≤ env.towerField m`, the transcendence degree of `F_m` over
   `F_{m - 1}` is infinite (`Cardinal.aleph0 ≤ Algebra.trdeg (F_{m-1}) (F_m)`).
-/

@[expose] public section

namespace NonPeriods

private lemma upper_unipotent_pow (c : ℂ) :
    ∀ k : ℕ, (!![(1 : ℂ), c; 0, 1] : Mat2 ℂ) ^ k = !![(1 : ℂ), (k : ℂ) * c; 0, 1]
  | 0 => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | k + 1 => by
    rw [pow_succ, upper_unipotent_pow c k]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_finite_order_fixed_line (M : Mat2 ℂ) (n : ℕ) (v : Fin 2 → ℂ)
    (hdet : Matrix.det M = 1) (hn : 1 ≤ n) (hpow : M ^ n = 1)
    (hv0 : v ≠ 0) (hfix : Matrix.mulVec M v = v) : M = 1 := by
  -- Choose an invertible basis change `P` with first column `v`.
  have hexP : ∃ P Pinv : Mat2 ℂ, P * Pinv = 1 ∧ Pinv * P = 1 ∧
      P 0 0 = v 0 ∧ P 1 0 = v 1 := by
    by_cases hv : v 0 ≠ 0
    · refine ⟨!![v 0, 0; v 1, 1], !![(v 0)⁻¹, 0; -(v 1) * (v 0)⁻¹, 1], ?_, ?_, rfl, rfl⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv]
    · push Not at hv
      have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv0
        ext i
        fin_cases i
        · exact hv
        · exact h1
      refine ⟨!![0, 1; v 1, 0], !![0, (v 1)⁻¹; 1, 0], ?_, ?_, hv.symm, rfl⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]
  obtain ⟨P, Pinv, hPPinv, hPinvP, hP00, hP10⟩ := hexP
  let N : Mat2 ℂ := Pinv * M * P
  -- `P *ᵥ ![1, 0] = v`.
  have hPe1 : Matrix.mulVec P ![1, 0] = v := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP00, hP10]
  -- `N *ᵥ ![1, 0] = ![1, 0]`.
  have hNe1 : Matrix.mulVec N ![1, 0] = ![1, 0] := by
    calc
      Matrix.mulVec (Pinv * M * P) ![1, 0]
        = Matrix.mulVec Pinv (Matrix.mulVec M (Matrix.mulVec P ![1, 0])) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec Pinv v := by rw [hPe1, hfix]
      _ = Matrix.mulVec Pinv (Matrix.mulVec P ![1, 0]) := by rw [hPe1]
      _ = Matrix.mulVec (Pinv * P) ![1, 0] := by rw [Matrix.mulVec_mulVec]
      _ = ![1, 0] := by rw [hPinvP, Matrix.one_mulVec]
  have hN00 : N 0 0 = 1 := by
    have h := congrFun hNe1 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hN10 : N 1 0 = 0 := by
    have h := congrFun hNe1 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  -- `det N = det M = 1`, hence `N 1 1 = 1`.
  have hdetN : Matrix.det N = 1 := by
    calc
      Matrix.det N = Matrix.det Pinv * Matrix.det M * Matrix.det P := by
        simp [N, Matrix.det_mul]
      _ = Matrix.det (Pinv * P) * Matrix.det M := by
        rw [Matrix.det_mul]
        ring
      _ = 1 := by rw [hPinvP, Matrix.det_one, hdet, one_mul]
  have hN11 : N 1 1 = 1 := by
    rw [Matrix.det_fin_two, hN00, hN10] at hdetN
    simpa using hdetN
  -- Thus `N = !![1, N 0 1; 0, 1]`.
  have hNform : N = !![(1 : ℂ), N 0 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN00, hN10, hN11]
  -- `N ^ n = Pinv * M ^ n * P = 1`.
  have hNpow_conj : ∀ k : ℕ, N ^ k = Pinv * M ^ k * P := by
    intro k
    induction k with
    | zero =>
      simpa [pow_zero] using hPinvP.symm
    | succ k ih =>
      calc
        N ^ (k + 1) = N ^ k * N := pow_succ N k
        _ = (Pinv * M ^ k * P) * (Pinv * M * P) := by rw [ih]
        _ = Pinv * M ^ k * (P * Pinv) * M * P := by simp [Matrix.mul_assoc]
        _ = Pinv * (M ^ k * M) * P := by rw [hPPinv]; simp [Matrix.mul_assoc]
        _ = Pinv * M ^ (k + 1) * P := by rw [pow_succ]
  have hNpow1 : N ^ n = 1 := by
    rw [hNpow_conj n, hpow, Matrix.mul_one, hPinvP]
  rw [hNform, upper_unipotent_pow] at hNpow1
  have hnc : (n : ℂ) * N 0 1 = 0 := by
    have h := congrFun (congrFun hNpow1 0) 1
    simpa using h
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN01 : N 0 1 = 0 := (mul_eq_zero.mp hnc).resolve_left hn_ne
  have hN1 : N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN00, hN01, hN10, hN11]
  calc
    M = 1 * M * 1 := by simp
    _ = (P * Pinv) * M * (P * Pinv) := by rw [hPPinv]
    _ = P * (Pinv * M * P) * Pinv := by simp [Matrix.mul_assoc]
    _ = P * N * Pinv := rfl
    _ = P * 1 * Pinv := by rw [hN1]
    _ = 1 := by rw [Matrix.mul_one, hPPinv]

private lemma tower_step_le_trdeg {Fprev L E Fcurr : Type}
    [Field Fprev] [Field L] [Field E] [Field Fcurr]
    [Algebra Fprev L] [Algebra L E] [Algebra L Fcurr] [Algebra Fprev Fcurr]
    [IsScalarTower Fprev L Fcurr]
    (inclEF : E →ₐ[L] Fcurr) (hinj : Function.Injective inclEF) :
    Algebra.trdeg L E ≤ Algebra.trdeg Fprev Fcurr := by
  have hE_le : Algebra.trdeg L E ≤ Algebra.trdeg L Fcurr :=
    trdeg_le_of_injective inclEF hinj
  have hadd : Algebra.trdeg Fprev L + Algebra.trdeg L Fcurr = Algebra.trdeg Fprev Fcurr :=
    trdeg_add_eq (A := Fcurr) Fprev L
  calc
    Algebra.trdeg L E ≤ Algebra.trdeg L Fcurr := hE_le
    _ ≤ Algebra.trdeg Fprev L + Algebra.trdeg L Fcurr := le_add_self
    _ = Algebra.trdeg Fprev Fcurr := hadd

private lemma tower_infinite_trdeg (k : Subfield ℂ) (env : PeriodEnv k) (m : ℕ)
    (sup : TowerNewformSupply k env m)
    (h_le : env.towerField (m - 1) ≤ env.towerField m) :
    letI : Algebra (env.towerField (m - 1)) (env.towerField m) :=
      (IntermediateField.inclusion h_le).toAlgebra
    Cardinal.aleph0 ≤ Algebra.trdeg (env.towerField (m - 1)) (env.towerField m) := by
  set Fprev := env.towerField (m - 1)
  set Fcurr := env.towerField m
  set L : IntermediateField k ℂ :=
    (IntermediateField.adjoin Fprev {tPi}).restrictScalars k
  have hFprev_le_L : Fprev ≤ L := by
    intro x hx
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin Fprev {tPi}) ⟨x, hx⟩
  -- For every `r : ℕ`, show `(r : Cardinal) ≤ Algebra.trdeg Fprev Fcurr`.
  have hbound : ∀ r : ℕ, (r : Cardinal) ≤
      @Algebra.trdeg Fprev Fcurr _ _ (IntermediateField.inclusion h_le).toAlgebra := by
    intro r
    obtain ⟨A, hA_mem, ht_mem, ⟨hsep⟩⟩ := sup.family r
    -- `L ≤ Fcurr` since `Fprev ≤ Fcurr` and `tPi ∈ Fcurr`.
    have hL_le_Fcurr : L ≤ Fcurr := by
      let FcurrOverPrev : IntermediateField Fprev ℂ :=
        { Fcurr.toSubfield with algebraMap_mem' := fun x => h_le x.2 }
      have hsub : IntermediateField.adjoin Fprev ({tPi} : Set ℂ) ≤ FcurrOverPrev := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst hy
        exact ht_mem
      exact fun x hx => hsub hx
    -- `adjoin L (matEntries A) ≤ Fcurr`.
    set E := IntermediateField.adjoin L (matEntries A)
    have hE_le_Fcurr : E.restrictScalars k ≤ Fcurr := by
      let FcurrOverL : IntermediateField L ℂ :=
        { Fcurr.toSubfield with algebraMap_mem' := fun x => hL_le_Fcurr x.2 }
      have hsub : E ≤ FcurrOverL := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y ⟨i, p, q, rfl⟩
        exact hA_mem i p q
      exact fun x hx => hsub hx
    -- Lower bound `(3 * r : Cardinal) ≤ trdeg L E` via adjoint weight separation.
    have hcov : ∀ i : Fin r, hsep.kernelCoversFactor i := by
      intro i
      by_contra hnc
      have hsub := hsep.not_covers_imp_adj_subset i hnc
      have hmem : ((m - 1 : ℕ) : ℤ) ∈ EndWeights hsep.lo hsep.hi := by
        apply hsub
        simp [AdjointSL2Weights]
      rcases hmem with ⟨w₁, w₂, h1l, h1u, h2l, h2u, heq⟩
      have hlen := hsep.h_len
      omega
    have h3r_le_E : (3 * r : Cardinal) ≤ Algebra.trdeg L E :=
      hsep.orbit_trdeg_ge hcov
    -- Transport `trdeg L E ≤ trdeg Fprev Fcurr`.
    have hstep :
        Algebra.trdeg L E ≤
          @Algebra.trdeg Fprev Fcurr _ _ (IntermediateField.inclusion h_le).toAlgebra := by
      let instFL : Algebra Fprev L := (IntermediateField.inclusion hFprev_le_L).toAlgebra
      let instLF : Algebra L Fcurr := (IntermediateField.inclusion hL_le_Fcurr).toAlgebra
      let instFF : Algebra Fprev Fcurr := (IntermediateField.inclusion h_le).toAlgebra
      have hst : @IsScalarTower Fprev L Fcurr instFL.toSMul instLF.toSMul instFF.toSMul :=
        @IsScalarTower.of_algebraMap_eq Fprev L Fcurr _ _ _ instFL instLF instFF
          (fun _ => Subtype.ext rfl)
      let inclEF : @AlgHom L E Fcurr _ _ _ _ instLF :=
        { toFun := fun x => ⟨x.1, hE_le_Fcurr x.2⟩
          map_one' := Subtype.ext rfl
          map_mul' := fun _ _ => Subtype.ext rfl
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl
          commutes' := fun _ => Subtype.ext rfl }
      exact @tower_step_le_trdeg Fprev L E Fcurr _ _ _ _ instFL _ instLF instFF hst inclEF
        (fun _ _ h => Subtype.ext (congrArg (fun z : Fcurr => z.1) h))
    have hr_le_3r : (r : Cardinal) ≤ (3 * r : Cardinal) := by
      exact_mod_cast (show r ≤ 3 * r by omega)
    exact (hr_le_3r.trans h3r_le_E).trans hstep
  exact Cardinal.aleph0_le.mpr hbound

/-- **C07 (Theorem 3 & Theorem 4.6):** Pure `SL₂(ℂ)` finite-order fixed-line lemma and
infinite transcendence degree of every step `F_m / F_{m - 1}` (`m ≥ 2`). -/
theorem c07_period_field_tower_infinite_trdeg_proved :
    (∀ (M : Mat2 ℂ) (n : ℕ) (v : Fin 2 → ℂ),
      Matrix.det M = 1 → 1 ≤ n → M ^ n = 1 → v ≠ 0 → Matrix.mulVec M v = v → M = 1) ∧
    (∀ (k : Subfield ℂ) (env : PeriodEnv k) (m : ℕ),
      TowerNewformSupply k env m →
      (h_le : env.towerField (m - 1) ≤ env.towerField m) →
      letI : Algebra (env.towerField (m - 1)) (env.towerField m) :=
        (IntermediateField.inclusion h_le).toAlgebra
      Cardinal.aleph0 ≤ Algebra.trdeg (env.towerField (m - 1)) (env.towerField m)) :=
  ⟨sl2_finite_order_fixed_line, tower_infinite_trdeg⟩

end NonPeriods

end
