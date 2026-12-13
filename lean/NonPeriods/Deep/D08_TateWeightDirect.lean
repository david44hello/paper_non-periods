-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic

/-!
# Inverse powers of π from the lower weight bound

For any family of modular blocks the negative Tate weights alone exclude
all positive powers of the inverse of π from the effective ring. Squaring
removes the need for the imaginary unit in the base field.
-/

@[expose] public section

namespace NonPeriods

variable {k : Subfield ℂ} {env : PeriodEnv k} {r : ℕ} {d : Fin r → ℕ}
  {A : Fin r → Mat2 ℂ}

private lemma tPi_sq_neg : tPi ^ 2 = (-4 : ℂ) * (Real.pi : ℂ) ^ 2 := by
  unfold tPi
  rw [mul_pow, Complex.I_sq]
  ring

/-- A negative Tate power cannot have only nonnegative weights. -/
theorem tPi_inv_pow_not_effective (pw : ModularPeterWeylData k env d A)
    (m : ℕ) (hm : 1 ≤ m) : tPi⁻¹ ^ m ∉ env.P := by
  intro heff
  have hext : tPi⁻¹ ^ m ∈ modularExtRing k A :=
    (modularExtRing k A).pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr rfl))) m
  let w : PWWeight r := ⟨-(m : ℤ), fun _ => 0⟩
  have hw : w ∈ pw.occurring (tPi⁻¹ ^ m) := by
    have ho := pw.occurring_tPi_zpow (-(m : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at ho
    rw [ho]
    exact Finset.mem_singleton_self _
  have hmin : w.b ∈ IrrepWeights d w := ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  have h := (pw.weight_lower_bound hext heff le_rfl w hw w.b hmin).1
  change 0 ≤ -(m : ℤ) at h
  omega

/-- No descent or prior transcendence assumption is needed for the inverse-power
exclusion in the presence of the Peter–Weyl data. -/
theorem pi_inv_pow_not_effective (pw : ModularPeterWeylData k env d A)
    (n : ℕ) (hn : 1 ≤ n) : (Real.pi : ℂ)⁻¹ ^ n ∉ env.P := by
  intro heff
  apply tPi_inv_pow_not_effective pw (2 * n) (by omega)
  have hscale : (-4 : ℂ)⁻¹ ∈ env.P := by
    simpa only [map_inv₀, map_neg, map_ofNat] using env.P.algebraMap_mem ((-4 : k)⁻¹)
  rw [pow_mul, inv_pow, tPi_sq_neg, mul_inv, mul_pow, ← inv_pow, pow_right_comm]
  exact env.P.mul_mem (env.P.pow_mem hscale n) (env.P.pow_mem heff 2)

/-- The same weight obstruction forces π to be transcendental over the base. -/
theorem pi_transcendental_of_weights (pw : ModularPeterWeylData k env d A) :
    Transcendental k (Real.pi : ℂ) := by
  intro halg
  have hfour : IsAlgebraic k (-4 : ℂ) := by
    simpa only [map_neg, map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (-4 : k))
  have hsq : IsAlgebraic k (tPi ^ 2) := by
    rw [tPi_sq_neg]
    exact hfour.mul (halg.pow 2)
  apply tPi_inv_pow_not_effective pw 2 (by decide)
  rw [inv_pow]
  exact env.P.inv_mem_of_algebraic (x := ⟨_, env.P.pow_mem env.tPi_mem_P 2⟩) hsq

end NonPeriods

end
