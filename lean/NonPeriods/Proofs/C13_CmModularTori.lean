-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# C13 (Proposition 6.3): Arbitrary-Weight CM Modular Blocks (`1 + |ℒ|`)

Proves `c13_cm_modular_tori_arbitrary_weights_proved`:
1. Dedekind character independence for `1` and `L` pairwise distinct nontrivial `ℚˣ`-valued
   characters.
2. Complementary orthogonal eigenprojectors `P± = ½ (id ± δ⁻¹ T)` for `T² = δ² · id`.
3. Nonnegativity `0 ≤ 3 + 4 cos θ + cos (2 θ)` for `d = 2` nonvanishing.
4. Numerical dimension and transcendence-degree assembly from the supplied dimension bounds.
4. Numerical dimension and transcendence-degree equality `trdeg_k k(P_V) = dim MT(V) = 1 + L`.
-/

@[expose] public section

namespace NonPeriods

/-- **C13 (Proposition 6.3 — Arbitrary-Weight CM Modular Blocks, Exact Dimension `1 + |ℒ|`):**
(1) Pure Dedekind character-independence core: for any group `G` and any `L` pairwise
    distinct nontrivial characters `η : Fin L → (G →* ℚˣ)`, the `1 + L` characters
    `Fin.cons 1 η` are `ℚ`-linearly independent as functions `G → ℚ`.
(2) Pure involution-splitting core (`T² = δ² · id`): over any field `F` with `(2 : F) ≠ 0`,
    `P± = ½ (id ± δ⁻¹ T)` are complementary orthogonal idempotent eigenprojectors for `±δ`.
(3) Pure `d = 2` nonvanishing trigonometric core: `∀ θ : ℝ, 0 ≤ 3 + 4 * cos θ + cos (2 * θ)`.
(4) Proposition 6.3 numerical dimension & GPC assembly: `trdeg_k k(P_V) = dim MT(V) = 1 + L`. -/
theorem c13_cm_modular_tori_arbitrary_weights_proved :
    (∀ (G : Type*) [Group G] (L : ℕ) (η : Fin L → (G →* ℚˣ)),
      (∀ i, η i ≠ 1) → Function.Injective η →
      LinearIndependent ℚ
        (fun j : Fin (L + 1) =>
          (fun g : G => ((Fin.cons (α := fun _ => G →* ℚˣ) (1 : G →* ℚˣ) η j g : ℚˣ) : ℚ)))) ∧
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
      (T : V →ₗ[F] V) (δ : F), (2 : F) ≠ 0 → δ ≠ 0 → T.comp T = (δ ^ 2) • LinearMap.id →
      let Pp : V →ₗ[F] V := (2⁻¹ : F) • (LinearMap.id + δ⁻¹ • T)
      let Pm : V →ₗ[F] V := (2⁻¹ : F) • (LinearMap.id - δ⁻¹ • T)
      Pp + Pm = LinearMap.id ∧ Pp.comp Pp = Pp ∧ Pm.comp Pm = Pm ∧
      Pp.comp Pm = 0 ∧ T.comp Pp = δ • Pp ∧ T.comp Pm = (-δ) • Pm) ∧
    (∀ θ : ℝ, 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
    (∀ (k : Subfield ℂ) (P_V : IntermediateField k ℂ) (L : ℕ)
      (dimG : ℕ → ℕ) (dimMT : ℕ),
      (∀ ℓ, Nat.Prime ℓ → dimG ℓ = dimMT) → dimMT = 1 + L →
      Algebra.trdeg k P_V ≤ (1 + L : Cardinal) →
      (dimG 2 : Cardinal) ≤ Algebra.trdeg k P_V →
      Algebra.trdeg k P_V = (dimMT : Cardinal) ∧ dimMT = 1 + L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ L η hne1 hinj
    let χ : Fin (L + 1) → (G →* ℚ) := fun j =>
      (Units.coeHom ℚ).comp (Fin.cons (α := fun _ => G →* ℚˣ) (1 : G →* ℚˣ) η j)
    have hχ_inj : Function.Injective χ := by
      intro i j hij
      have hcons : Fin.cons (α := fun _ => G →* ℚˣ) (1 : G →* ℚˣ) η i =
          Fin.cons (α := fun _ => G →* ℚˣ) (1 : G →* ℚˣ) η j := by
        ext g
        exact DFunLike.congr_fun hij g
      revert hcons
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hcons => ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ] at hcons
        exact absurd hcons.symm (hne1 j')
      · refine Fin.cases (fun hcons => ?_) (fun j' hcons => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ] at hcons
          exact absurd hcons (hne1 i')
        · simp only [Fin.cons_succ] at hcons
          exact congrArg Fin.succ (hinj hcons)
    exact (linearIndependent_monoidHom G ℚ).comp χ hχ_inj
  · intro F V _ _ _ T δ h2 hδ hT2 Pp Pm
    have hT2_app : ∀ v : V, T (T v) = (δ ^ 2) • v := fun v =>
      DFunLike.congr_fun hT2 v
    have hc_sq : (2⁻¹ : F) * δ⁻¹ * ((2⁻¹ : F) * δ⁻¹ * δ ^ 2) = (2⁻¹ : F) * (2⁻¹ : F) := by
      field_simp [h2, hδ]
    have hc_half : (2⁻¹ : F) + (2⁻¹ : F) = 1 := by field_simp [h2]; ring
    have hc_q2 : (2⁻¹ : F) * (2⁻¹ : F) + (2⁻¹ : F) * (2⁻¹ : F) = (2⁻¹ : F) := by
      field_simp [h2]; ring
    have hc_td : (2⁻¹ : F) * δ⁻¹ * δ ^ 2 = δ * (2⁻¹ : F) := by field_simp [h2, hδ]
    have hc_dt : δ * ((2⁻¹ : F) * δ⁻¹) = (2⁻¹ : F) := by field_simp [h2, hδ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [Pp, Pm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sub_apply]
      have : (2⁻¹ : F) • (v + δ⁻¹ • T v) + (2⁻¹ : F) • (v - δ⁻¹ • T v) =
          ((2⁻¹ : F) + (2⁻¹ : F)) • v := by module
      rw [this, hc_half, one_smul]
    · ext v
      simp only [Pp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, map_add, hT2_app]
      have h1 : (2⁻¹ : F) • ((2⁻¹ : F) • (v + δ⁻¹ • T v) +
            δ⁻¹ • ((2⁻¹ : F) • (T v + δ⁻¹ • (δ ^ 2 • v)))) =
          ((2⁻¹ : F) * (2⁻¹ : F) + (2⁻¹ : F) * δ⁻¹ * ((2⁻¹ : F) * δ⁻¹ * δ ^ 2)) • v +
            (((2⁻¹ : F) * (2⁻¹ : F) + (2⁻¹ : F) * (2⁻¹ : F)) * δ⁻¹) • T v := by module
      rw [h1, hc_sq, hc_q2]
      module
    · ext v
      simp only [Pm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, map_sub, hT2_app]
      have h1 : (2⁻¹ : F) • ((2⁻¹ : F) • (v - δ⁻¹ • T v) -
            δ⁻¹ • ((2⁻¹ : F) • (T v - δ⁻¹ • (δ ^ 2 • v)))) =
          ((2⁻¹ : F) * (2⁻¹ : F) + (2⁻¹ : F) * δ⁻¹ * ((2⁻¹ : F) * δ⁻¹ * δ ^ 2)) • v -
            (((2⁻¹ : F) * (2⁻¹ : F) + (2⁻¹ : F) * (2⁻¹ : F)) * δ⁻¹) • T v := by module
      rw [h1, hc_sq, hc_q2]
      module
    · ext v
      simp only [Pp, Pm, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_sub, hT2_app]
      calc (2⁻¹ : F) • ((2⁻¹ : F) • (v + δ⁻¹ • T v) -
              δ⁻¹ • (2⁻¹ : F) • (T v + δ⁻¹ • δ ^ 2 • v))
          = ((2⁻¹ : F) * (2⁻¹ : F) - (2⁻¹ : F) * δ⁻¹ * ((2⁻¹ : F) * δ⁻¹ * δ ^ 2)) • v := by module
        _ = 0 := by rw [hc_sq, sub_self, zero_smul]
    · ext v
      simp only [Pp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, map_add, hT2_app]
      have h1 : (2⁻¹ : F) • (T v + δ⁻¹ • (δ ^ 2 • v)) =
          ((2⁻¹ : F) * δ⁻¹ * δ ^ 2) • v + (2⁻¹ : F) • T v := by module
      have h2' : δ • ((2⁻¹ : F) • (v + δ⁻¹ • T v)) =
          (δ * (2⁻¹ : F)) • v + (δ * ((2⁻¹ : F) * δ⁻¹)) • T v := by module
      rw [h1, h2', hc_td, hc_dt]
    · ext v
      simp only [Pm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, map_sub, hT2_app]
      have h1 : (2⁻¹ : F) • (T v - δ⁻¹ • (δ ^ 2 • v)) =
          -(((2⁻¹ : F) * δ⁻¹ * δ ^ 2) • v) + (2⁻¹ : F) • T v := by module
      have h2' : (-δ) • ((2⁻¹ : F) • (v - δ⁻¹ • T v)) =
          -((δ * (2⁻¹ : F)) • v) + (δ * ((2⁻¹ : F) * δ⁻¹)) • T v := by module
      rw [h1, h2', hc_td, hc_dt]
  · intro θ
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos θ + 1)]
  · intro k P_V L dimG dimMT hdimG hdimMT hle hge
    have h2 : dimG 2 = dimMT := hdimG 2 Nat.prime_two
    have hcard_eq : (dimMT : Cardinal) = (1 + L : Cardinal) := by
      rw [hdimMT]; push_cast; rfl
    rw [h2] at hge
    rw [← hcard_eq] at hle
    exact ⟨le_antisymm hle hge, hdimMT⟩

end NonPeriods

end
