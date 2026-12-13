-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Positivity of `Δ(iy)`, Strict Positivity of `L(Δ, m)`, and Analytic Mellin Normalization

Proves unconditionally in pure Mathlib:
1. `delta_imag_axis_pos`: For every real `y > 0`, Ramanujan's modular discriminant
   `Δ(i y)` is strictly positive real (`0 < (Δ(i y)).re` and `(Δ(i y)).im = 0`),
   directly from the full infinite product `discriminant_eq_q_prod`.
2. `delta_L_real_pos` and `delta_L_pos_and_ne_zero`: For every real `s > 0` (and in
   particular every integer `m ≥ 1`), the actual Mathlib `L`-value
   `ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant (m : ℂ)` is
   strictly positive real and therefore nonzero.
3. `modular_mellin_normalization`: Exact analytic Mellin identity on Mathlib's
   `ModularForm.L` and `mellin` for every cusp form `f` of positive weight `k`
   and every critical integer `1 ≤ j ≤ d`:
   `(2πi)^d · i^j · mellin (y ↦ f(iy)) j = (-1)^j · (j - 1)! · (2πi)^{d - j} · L(f, j)`.
-/

@[expose] public section

open Complex UpperHalfPlane MeasureTheory Set Filter
open scoped Real

namespace NonPeriods

/-! ## 1. Strict Positivity of Ramanujan's Discriminant on the Positive Imaginary Axis -/

private lemma qParam_one_I_mul_ofReal (y : ℝ) :
    Function.Periodic.qParam 1 (Complex.I * (y : ℂ)) = (Real.exp (-2 * Real.pi * y) : ℂ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [Complex.ofReal_exp]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ))
      = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (y : ℂ) := by ring
    _ = 2 * (Real.pi : ℂ) * (-1) * (y : ℂ) := by rw [hI]
    _ = ((-2 * Real.pi * y : ℝ) : ℂ) := by push_cast; ring

private lemma summable_log_one_sub_geom {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (24 : ℝ) * Real.log (1 - r ^ (n + 1))) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : Summable (fun n : ℕ => (24 / (1 - r)) * (r ^ (n + 1))) := by
    have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
    have hg1 : Summable (fun n : ℕ => r ^ (n + 1)) := by
      simpa [pow_succ'] using hg.mul_left r
    exact hg1.mul_left (24 / (1 - r))
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  have hrn_pos : 0 < r ^ (n + 1) := pow_pos hr0 (n + 1)
  have hrn_le : r ^ (n + 1) ≤ r := by
    have : r ^ (n + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_le_succ (Nat.zero_le n))
    simpa using this
  have h1mrn_pos : 0 < 1 - r ^ (n + 1) := by linarith
  have h1mrn_le : 1 - r ^ (n + 1) ≤ 1 := by linarith
  have hlog_nonpos : Real.log (1 - r ^ (n + 1)) ≤ 0 := Real.log_nonpos h1mrn_pos.le h1mrn_le
  have hneg_log_le : -Real.log (1 - r ^ (n + 1)) ≤ r ^ (n + 1) / (1 - r) := by
    have hinv_pos : 0 < (1 - r ^ (n + 1))⁻¹ := inv_pos.mpr h1mrn_pos
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : (1 - r ^ (n + 1))⁻¹ - 1 = r ^ (n + 1) / (1 - r ^ (n + 1)) := by
      field_simp [h1mrn_pos.ne']
      ring
    rw [h2] at h1
    have hden : 1 - r ≤ 1 - r ^ (n + 1) := by linarith
    have h3 : r ^ (n + 1) / (1 - r ^ (n + 1)) ≤ r ^ (n + 1) / (1 - r) :=
      div_le_div_of_nonneg_left hrn_pos.le h1mr hden
    exact h1.trans h3
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog_nonpos)]
  calc
    -((24 : ℝ) * Real.log (1 - r ^ (n + 1)))
      = 24 * (-Real.log (1 - r ^ (n + 1))) := by ring
    _ ≤ 24 * (r ^ (n + 1) / (1 - r)) :=
      mul_le_mul_of_nonneg_left hneg_log_le (by norm_num)
    _ = 24 / (1 - r) * r ^ (n + 1) := by ring

/-- Ramanujan's modular discriminant `Δ(i y)` is strictly positive real for every `y > 0`. -/
theorem delta_imag_axis_pos (y : ℝ) (hy : 0 < y) :
    let z : ℍ := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
    0 < (ModularForm.discriminant z).re ∧ (ModularForm.discriminant z).im = 0 := by
  intro z
  set r : ℝ := Real.exp (-2 * Real.pi * y)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    nlinarith
  have hsum_real : Summable (fun n : ℕ => (24 : ℝ) * Real.log (1 - r ^ (n + 1))) :=
    summable_log_one_sub_geom hr0 hr1
  set S : ℝ := ∑' n : ℕ, (24 : ℝ) * Real.log (1 - r ^ (n + 1))
  have hHasSum_real : HasSum (fun n : ℕ => (24 : ℝ) * Real.log (1 - r ^ (n + 1))) S :=
    hsum_real.hasSum
  have hHasSum_complex :
      HasSum (fun n : ℕ => (((24 : ℝ) * Real.log (1 - r ^ (n + 1)) : ℝ) : ℂ)) (S : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum hHasSum_real
  have hHasProd :
      HasProd (Complex.exp ∘ fun n : ℕ => (((24 : ℝ) * Real.log (1 - r ^ (n + 1)) : ℝ) : ℂ))
        (Complex.exp (S : ℂ)) :=
    hHasSum_complex.cexp
  have hq : Function.Periodic.qParam 1 (z : ℂ) = (r : ℂ) := by
    simpa [z, r] using qParam_one_I_mul_ofReal y
  have hterm :
      (Complex.exp ∘ fun n : ℕ => (((24 : ℝ) * Real.log (1 - r ^ (n + 1)) : ℝ) : ℂ)) =
        fun n : ℕ => (1 - ModularForm.eta_q n (z : ℂ)) ^ 24 := by
    funext n
    simp only [Function.comp_apply, ModularForm.eta_q, hq]
    have hrn_lt : r ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)
    have hpos : 0 < 1 - r ^ (n + 1) := sub_pos.mpr hrn_lt
    have hexp_eq : Real.exp ((24 : ℝ) * Real.log (1 - r ^ (n + 1))) = (1 - r ^ (n + 1)) ^ 24 := by
      rw [show (24 : ℝ) * Real.log (1 - r ^ (n + 1)) = (24 : ℕ) * Real.log (1 - r ^ (n + 1)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hpos]
    rw [← Complex.ofReal_exp (24 * Real.log (1 - r ^ (n + 1))), hexp_eq]
    push_cast
    rfl
  rw [hterm] at hHasProd
  have htprod : (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24) = (Real.exp S : ℂ) := by
    rw [hHasProd.tprod_eq, ← Complex.ofReal_exp]
  have hΔ : ModularForm.discriminant z = ((r * Real.exp S : ℝ) : ℂ) := by
    rw [ModularForm.discriminant_eq_q_prod z, hq, htprod, ← Complex.ofReal_mul]
  rw [hΔ]
  exact ⟨mul_pos hr0 (Real.exp_pos S), Complex.ofReal_im _⟩

/-- Same positivity statement phrased directly using `UpperHalfPlane.ofComplex (I * y)`. -/
theorem delta_ofComplex_imag_axis_pos (y : ℝ) (hy : 0 < y) :
    0 < (ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))).re ∧
      (ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))).im = 0 := by
  have him : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  exact delta_imag_axis_pos y hy

/-! ## 2. Strict Positivity and Nonvanishing of `ModularForm.L` for Ramanujan's `Δ` -/

/-- For every real `s`, the completed `L`-value `ModularForm.Λ hk CuspForm.discriminant s`
is strictly positive real. -/
theorem delta_Lambda_real_pos (s : ℝ) :
    0 < (ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant (s : ℂ)).re ∧
      (ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant (s : ℂ)).im = 0 := by
  have hk : (0 : ℤ) < 12 := by norm_num
  have hMellin := (CuspForm.isStrongFEPair hk CuspForm.discriminant).hasMellin (s : ℂ)
  have hConv :
      MellinConvergent (fun t : ℝ => (CuspForm.discriminant : ℍ → ℂ)
        (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (s : ℂ) := hMellin.1
  have hEq :
      ModularForm.Λ hk CuspForm.discriminant (s : ℂ) =
        mellin (fun t : ℝ => ModularForm.discriminant
          (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (s : ℂ) := by
    simpa [CuspForm.coe_discriminant] using
      congrFun (CuspForm.Λ_eq_mellin hk CuspForm.discriminant) (s : ℂ)
  let g : ℝ → ℝ := fun t =>
    t ^ (s - 1) * (ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re
  have hIntegrand_eq :
      Set.EqOn
        (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) •
          ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
        (fun t : ℝ => (g t : ℂ)) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hΔpos := delta_ofComplex_imag_axis_pos t ht0
    have hΔreal :
        ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) =
          ((ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hΔpos.2]
    simp only [g, smul_eq_mul]
    rw [hΔreal, Complex.ofReal_mul]
    congr 1
    rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht0.le]
  have hIntComplex :
      IntegrableOn (fun t : ℝ => (g t : ℂ)) (Set.Ioi (0 : ℝ)) volume := by
    have hConv' :
        IntegrableOn
          (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) •
            ModularForm.discriminant (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
          (Set.Ioi (0 : ℝ)) volume := by
      simpa [MellinConvergent, CuspForm.coe_discriminant] using hConv
    exact hConv'.congr_fun hIntegrand_eq measurableSet_Ioi
  have hIntReal : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hre := Complex.reCLM.integrable_comp hIntComplex
    simpa [IntegrableOn, Function.comp_def] using hre
  have hΛ_eq_real :
      ModularForm.Λ hk CuspForm.discriminant (s : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), g t : ℝ) : ℂ) := by
    rw [hEq, mellin, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hIntegrand_eq]
    exact integral_ofReal
  rw [hΛ_eq_real]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  have hg_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g t := by
    intro t ht
    exact mul_pos (Real.rpow_pos_of_pos ht (s - 1)) (delta_ofComplex_imag_axis_pos t ht).1
  have hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hg_pos t ht).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hg_nonneg hIntReal]
  have hsupp : Set.Ioi (0 : ℝ) ⊆ Function.support g := by
    intro t ht
    exact (hg_pos t ht).ne'
  have hvol_pos : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := by
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  calc
    (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := hvol_pos
    _ = volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply_self]
    _ ≤ volume.restrict (Set.Ioi (0 : ℝ)) (Function.support g) :=
      measure_mono hsupp

/-- Named positivity proof for Ramanujan's `Δ` weight `12 > 0` (avoids tactic-generated
auxiliary constants inside locked signatures). -/
theorem deltaWeightPos : (0 : ℤ) < 12 := by decide

/-- For every real `s > 0`, the actual Mathlib `L`-value of Ramanujan's `Δ` is strictly
positive real and hence nonzero. -/
theorem delta_L_real_pos (s : ℝ) (hs : 0 < s) :
    0 < (ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ)).re ∧
      (ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ)).im = 0 ∧
      ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ) ≠ 0 := by
  have hk : (0 : ℤ) < 12 := deltaWeightPos
  have hΛ := delta_Lambda_real_pos s
  have hΛ_eq :
      ModularForm.Λ hk CuspForm.discriminant (s : ℂ) =
        ((ModularForm.Λ hk CuspForm.discriminant (s : ℂ)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hΛ.2]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hGammaℂ_eq :
      Complex.Gammaℂ (s : ℂ) = ((2 * (2 * Real.pi) ^ (-s) * Real.Gamma s : ℝ) : ℂ) := by
    rw [Complex.Gammaℂ]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl]
    rw [← Complex.ofReal_cpow h2pi_pos.le, Complex.Gamma_ofReal]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  have hGammaℂ_pos : (0 : ℝ) < 2 * (2 * Real.pi) ^ (-s) * Real.Gamma s :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos h2pi_pos (-s))) (Real.Gamma_pos_of_pos hs)
  set val : ℝ :=
    (ModularForm.Λ hk CuspForm.discriminant (s : ℂ)).re *
      (2 / (2 * (2 * Real.pi) ^ (-s) * Real.Gamma s))
  have hL_eq : ModularForm.L hk CuspForm.discriminant (s : ℂ) = (val : ℂ) := by
    change ModularForm.Λ hk CuspForm.discriminant (s : ℂ) * (2 / Complex.Gammaℂ (s : ℂ)) = (val : ℂ)
    rw [hΛ_eq, hGammaℂ_eq]
    simp only [val, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hre_pos : 0 < val := mul_pos hΛ.1 (div_pos two_pos hGammaℂ_pos)
  rw [hL_eq]
  refine ⟨by simpa using hre_pos, Complex.ofReal_im _, ?_⟩
  exact Complex.ofReal_ne_zero.mpr hre_pos.ne'

/-- For every integer `m ≥ 1`, Ramanujan's `L`-value `L(Δ, m)` (as defined by Mathlib's
`ModularForm.L`) is strictly positive real and therefore nonzero. -/
theorem delta_L_pos_and_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    0 < (ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)).re ∧
      (ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ)).im = 0 ∧
      ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  simpa using delta_L_real_pos (m : ℝ) hm_pos

/-- Direct nonvanishing corollary for `L(Δ, m)` (`m ≥ 1`). -/
theorem delta_L_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    ModularForm.L deltaWeightPos CuspForm.discriminant (m : ℂ) ≠ 0 :=
  (delta_L_pos_and_ne_zero m hm).2.2

/-! ## 3. Exact Analytic Mellin Normalization on Mathlib's `ModularForm.L` -/

private lemma tPi_mellin_pow_identity (d j : ℕ) (hjd : j ≤ d) :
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

/-- Exact `Gammaℂ` evaluation at a positive integer `j ≥ 1`:
`Gammaℂ j = 2 * ((2 * π) ^ j)⁻¹ * (j - 1)!`. -/
lemma Gammaℂ_nat_eq (j : ℕ) (hj : 1 ≤ j) :
    Complex.Gammaℂ (j : ℂ) =
      2 * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ * ((Nat.factorial (j - 1) : ℕ) : ℂ) := by
  rw [Complex.Gammaℂ, Complex.cpow_neg, Complex.cpow_natCast]
  have hΓ : Complex.Gamma (j : ℂ) = ((Nat.factorial (j - 1) : ℕ) : ℂ) := by
    have hj_eq : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by
      have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
      exact_mod_cast hsub.symm
    rw [hj_eq, Complex.Gamma_nat_eq_factorial]
  rw [hΓ]

/-- Analytic Mellin normalization for any cusp form `f` of positive weight `k` on any
arithmetic subgroup `Γ`, linking Mathlib's `mellin` transform directly to Mathlib's
`ModularForm.L`:
`(2πi)^d · i^j · mellin (y ↦ f(i y)) j = (-1)^j · (j - 1)! · (2πi)^{d - j} · L(f, j)`. -/
theorem modular_mellin_normalization
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    tPi ^ d * Complex.I ^ j *
      mellin (fun y : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))) (j : ℂ) =
      (-1 : ℂ) ^ j * (Nat.factorial (j - 1) : ℂ) * tPi ^ (d - j) *
        ModularForm.L hk f (j : ℂ) := by
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ j ≠ 0 :=
    pow_ne_zero j (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hfac : ((Nat.factorial (j - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  have hΛ :
      mellin (fun y : ℝ => f (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ)))) (j : ℂ) =
        ModularForm.Λ hk f (j : ℂ) := by
    exact (congrFun (CuspForm.Λ_eq_mellin hk f) (j : ℂ)).symm
  have hL_rel :
      ModularForm.L hk f (j : ℂ) =
        ModularForm.Λ hk f (j : ℂ) * ((2 * (Real.pi : ℂ)) ^ j / (Nat.factorial (j - 1) : ℂ)) := by
    rw [ModularForm.L, Gammaℂ_nat_eq j hj1]
    field_simp [h2pi_pow, hfac]
  have hΛ_from_L :
      ModularForm.Λ hk f (j : ℂ) =
        (Nat.factorial (j - 1) : ℂ) * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ *
          ModularForm.L hk f (j : ℂ) := by
    rw [hL_rel]
    field_simp [h2pi_pow, hfac]
  rw [hΛ, hΛ_from_L]
  calc
    tPi ^ d * Complex.I ^ j *
        ((Nat.factorial (j - 1) : ℂ) * ((2 * (Real.pi : ℂ)) ^ j)⁻¹ * ModularForm.L hk f (j : ℂ))
      = (Nat.factorial (j - 1) : ℂ) *
          (tPi ^ d * Complex.I ^ j * ((2 * (Real.pi : ℂ)) ^ j)⁻¹) *
          ModularForm.L hk f (j : ℂ) := by ring
    _ = (Nat.factorial (j - 1) : ℂ) * ((-1 : ℂ) ^ j * tPi ^ (d - j)) *
          ModularForm.L hk f (j : ℂ) := by rw [tPi_mellin_pow_identity d j hjd]
    _ = (-1 : ℂ) ^ j * (Nat.factorial (j - 1) : ℂ) * tPi ^ (d - j) *
          ModularForm.L hk f (j : ℂ) := by ring

end NonPeriods

end
