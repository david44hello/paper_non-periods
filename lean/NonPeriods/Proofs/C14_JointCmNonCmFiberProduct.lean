-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# C14 (Corollary 6.4 & Theorem 5(1)): Joint CM and Non-CM Fiber Product (`1 + |ℒ| + 3 R_nc`)

Proves `c14_joint_cm_noncm_fiber_product_proved`:
1. Group-theoretic fiber-product rigidity: any subgroup of `GroupFiberProduct pT pH`
   surjecting onto `T` and containing `{1} × ker pH` equals `GroupFiberProduct pT pH`.
2. Numerical dimension arithmetic `(1 + L) + (1 + 3 R_nc) - 1 = 1 + L + 3 R_nc` and
   transcendence-degree equality `trdeg_k k(P_V) = dimMT = 1 + L + 3 R_nc` from the supplied
   dimension and transcendence-degree bounds.
-/

@[expose] public section

namespace NonPeriods

/-- **C14 (Corollary 6.4 & Theorem 5(1) — Joint CM + Non-CM Fiber Product & Exact Dimension):**
(1) Pure group-theoretic fiber-product rigidity: any subgroup `G ≤ GroupFiberProduct pT pH`
    that surjects onto `T` and contains `{1} × ker pH` equals the full fiber product
    `GroupFiberProduct pT pH`.
(2) Corollary 6.4 & Theorem 5(1) numerical dimension and transcendence-degree equality:
    `(1 + L) + (1 + 3 R_nc) - 1 = 1 + L + 3 R_nc`, yielding
    `trdeg_k k(P_V) = dim MT(V) = 1 + L + 3 R_nc`. -/
theorem c14_joint_cm_noncm_fiber_product_proved :
    (∀ (T H Q : Type*) [Group T] [Group H] [Group Q]
      (pT : T →* Q) (pH : H →* Q) (G : Subgroup (T × H)),
      G ≤ GroupFiberProduct pT pH →
      (∀ t : T, ∃ h : H, (t, h) ∈ G) →
      (∀ h : H, pH h = 1 → ((1 : T), h) ∈ G) →
      G = GroupFiberProduct pT pH) ∧
    (∀ (k : Subfield ℂ) (P_V : IntermediateField k ℂ) (L R_nc : ℕ)
      (dimG : ℕ → ℕ) (dimMT : ℕ),
      (∀ ℓ, Nat.Prime ℓ → dimG ℓ = dimMT) →
      dimMT = (1 + L) + (1 + 3 * R_nc) - 1 →
      Algebra.trdeg k P_V ≤ (1 + L + 3 * R_nc : Cardinal) →
      (dimG 2 : Cardinal) ≤ Algebra.trdeg k P_V →
      Algebra.trdeg k P_V = (dimMT : Cardinal) ∧ dimMT = 1 + L + 3 * R_nc) := by
  refine ⟨?_, ?_⟩
  · intro T H Q _ _ _ pT pH G hG hSurj hKer
    refine le_antisymm hG ?_
    rintro ⟨t, h⟩ hmem
    have hpEq : pT t = pH h := hmem
    rcases hSurj t with ⟨h₀, hh₀G⟩
    have hp₀ : pT t = pH h₀ := hG hh₀G
    have hker_eq : pH (h₀⁻¹ * h) = 1 := by
      rw [map_mul, map_inv, ← hp₀, hpEq, inv_mul_cancel]
    have h1G : ((1 : T), h₀⁻¹ * h) ∈ G := hKer (h₀⁻¹ * h) hker_eq
    have hprod : (t, h) = (t, h₀) * ((1 : T), h₀⁻¹ * h) := by
      ext <;> simp
    rw [hprod]
    exact G.mul_mem hh₀G h1G
  · intro k P_V L R_nc dimG dimMT hdimG hdimMT hle hge
    have hdim_exact : dimMT = 1 + L + 3 * R_nc := by omega
    have h2 : dimG 2 = dimMT := hdimG 2 Nat.prime_two
    have hcard_eq : (dimMT : Cardinal) = (1 + L + 3 * R_nc : Cardinal) := by
      rw [hdim_exact]; push_cast; rfl
    rw [h2] at hge
    rw [← hcard_eq] at hle
    exact ⟨le_antisymm hle hge, hdim_exact⟩

end NonPeriods

end
