-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic

/-!
# C08 — Kuga–Sato Normalizations, Nebentypus Triviality, and Skew-Symmetric Petersson Pairing

Proves Propositions 5.1 and 5.2 algebraic cores:
1. Exact Mellin `2πi`-normalization identity:
   `(2πi)^d · i^j · (2π)^{-j} = (-1)^j · (2πi)^{d - j}` for `1 ≤ j ≤ d`.
2. Real-coefficient non-CM dichotomy: `a_p ∈ ℝ` and `a_p = ε(p)⁻¹ a_p` (`ε(p) ≠ 0`) forces
   either `ε ≡ 1` or `∃ p, ε(p) ≠ 1` with `∀ p, a_p = ε(p) a_p`.
3. Skew-symmetric Betti cup-product Petersson identity:
   `Q (ω⁺ e⁺ + ω⁻ e⁻) (ω⁺ e⁺ - ω⁻ e⁻) = -2 · Q(e⁺, e⁻) · ω⁺ ω⁻`.
4. Negative `t`-exponent extraction from `ModularNormalizationData`:
   for `1 ≤ j ≤ d - 1` with `L(f, j) ≠ 0`, `L(f, j) = t^{-(d - j)} (α ω⁺ + β ω⁻)`
   with `-(d - j) ≤ -1`.
-/

@[expose] public section

namespace NonPeriods

private lemma tPi_ne_zero_c08 : tPi ≠ 0 := by
  unfold tPi
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero

private lemma mellin_two_pi_i_identity (d j : ℕ) (_hj1 : 1 ≤ j) (hjd : j ≤ d) :
    tPi ^ d * Complex.I ^ j * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ =
      (-1 : ℂ) ^ j * tPi ^ (d - j) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ j ≠ 0 := pow_ne_zero j h2pi
  have hd_split : tPi ^ d = tPi ^ (d - j) * tPi ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjd]
  have ht_pow : tPi ^ j = (2 * (Real.pi : ℂ)) ^ j * Complex.I ^ j := by
    unfold tPi
    rw [mul_pow]
  have hI_sq : Complex.I ^ j * Complex.I ^ j = (-1 : ℂ) ^ j := by
    rw [← mul_pow, Complex.I_mul_I]
  rw [hd_split, ht_pow]
  calc
    tPi ^ (d - j) * ((2 * (Real.pi : ℂ)) ^ j * Complex.I ^ j) * Complex.I ^ j *
        ((2 * (Real.pi : ℂ)) ^ j)⁻¹
      = tPi ^ (d - j) * (Complex.I ^ j * Complex.I ^ j) *
          ((2 * (Real.pi : ℂ)) ^ j * ((2 * (Real.pi : ℂ)) ^ j)⁻¹) := by ring
    _ = tPi ^ (d - j) * (-1 : ℂ) ^ j * 1 := by
          rw [hI_sq, mul_inv_cancel₀ h2pi_pow]
    _ = (-1 : ℂ) ^ j * tPi ^ (d - j) := by ring

private lemma real_coeff_nebentypus_dichotomy (a ε : ℕ → ℂ)
    (ha : ∀ p, starRingEnd ℂ (a p) = a p)
    (hε : ∀ p, ε p ≠ 0)
    (hεa : ∀ p, starRingEnd ℂ (a p) = (ε p)⁻¹ * a p) :
    (∀ p, ε p = 1) ∨ ((∃ p, ε p ≠ 1) ∧ ∀ p, a p = ε p * a p) := by
  by_cases h1 : ∀ p, ε p = 1
  · exact Or.inl h1
  · right
    push Not at h1
    refine ⟨h1, fun p => ?_⟩
    have heq : a p = (ε p)⁻¹ * a p := (ha p).symm.trans (hεa p)
    have hmul := congrArg (fun x => ε p * x) heq
    rw [← mul_assoc, mul_inv_cancel₀ (hε p), one_mul] at hmul
    exact hmul.symm

private lemma skew_symmetric_cup_product {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hQ : ∀ u v, Q u v = - Q v u)
    (e_p e_m : V) (ω_p ω_m : ℂ) :
    Q (ω_p • e_p + ω_m • e_m) (ω_p • e_p - ω_m • e_m) =
      (-2 : ℂ) * Q e_p e_m * (ω_p * ω_m) := by
  have hdiag : ∀ u : V, Q u u = 0 := by
    intro u
    have h := hQ u u
    have h2 : Q u u + Q u u = 0 := by
      calc
        Q u u + Q u u = -Q u u + Q u u := by rw [← h]
        _ = 0 := neg_add_cancel (Q u u)
    have h2' : (2 : ℂ) * Q u u = 0 := by
      simpa [two_mul] using h2
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
  have hpp : Q e_p e_p = 0 := hdiag e_p
  have hmm : Q e_m e_m = 0 := hdiag e_m
  have hmp : Q e_m e_p = - Q e_p e_m := hQ e_m e_p
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hpp, hmm, hmp]
  ring

private lemma negative_t_exponent_extraction (k : Subfield ℂ) (d : ℕ) (A : Mat2 ℂ)
    (norm : ModularNormalizationData k d A) (j : ℕ) (hj1 : 1 ≤ j) (hjd : j + 1 ≤ d)
    (hL : norm.Lval j ≠ 0) :
    ∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧
      norm.Lval j = tPi ^ (-((d - j : ℕ) : ℤ)) * ((α : ℂ) * A 0 0 + (β : ℂ) * A 1 0) ∧
      -((d - j : ℕ) : ℤ) ≤ -1 := by
  obtain ⟨α, β, hrel, hne⟩ := norm.crit_lincomb j hj1 (by omega)
  refine ⟨α, β, hne hL, ?_, by omega⟩
  have hpow_ne : tPi ^ (d - j) ≠ 0 := pow_ne_zero (d - j) tPi_ne_zero_c08
  rw [zpow_neg, zpow_natCast, ← hrel, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]

/-- **C08 (Propositions 5.1 & 5.2):** Exact `2πi`-normalizations, real-coefficient nebentypus
dichotomy, skew-symmetric cup-product Petersson identity, and negative `t`-exponent extraction. -/
theorem c08_kuga_sato_normalizations_and_petersson_proved :
    (∀ d j : ℕ, 1 ≤ j → j ≤ d →
      tPi ^ d * Complex.I ^ j * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ =
        (-1 : ℂ) ^ j * tPi ^ (d - j)) ∧
    (∀ (a ε : ℕ → ℂ),
      (∀ p, starRingEnd ℂ (a p) = a p) → (∀ p, ε p ≠ 0) →
      (∀ p, starRingEnd ℂ (a p) = (ε p)⁻¹ * a p) →
      (∀ p, ε p = 1) ∨ ((∃ p, ε p ≠ 1) ∧ ∀ p, a p = ε p * a p)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ),
      (∀ u v, Q u v = - Q v u) →
      ∀ (e_p e_m : V) (ω_p ω_m : ℂ),
        Q (ω_p • e_p + ω_m • e_m) (ω_p • e_p - ω_m • e_m) =
          (-2 : ℂ) * Q e_p e_m * (ω_p * ω_m)) ∧
    (∀ (k : Subfield ℂ) (d : ℕ) (A : Mat2 ℂ) (norm : ModularNormalizationData k d A)
      (j : ℕ), 1 ≤ j → j + 1 ≤ d → norm.Lval j ≠ 0 →
      ∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧
        norm.Lval j = tPi ^ (-((d - j : ℕ) : ℤ)) * ((α : ℂ) * A 0 0 + (β : ℂ) * A 1 0) ∧
        -((d - j : ℕ) : ℤ) ≤ -1) :=
  ⟨mellin_two_pi_i_identity, real_coeff_nebentypus_dichotomy,
   fun _ _ _ Q hQ => skew_symmetric_cup_product Q hQ,
   negative_t_exponent_extraction⟩

end NonPeriods

end
