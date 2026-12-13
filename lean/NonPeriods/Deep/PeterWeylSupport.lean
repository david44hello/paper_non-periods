-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Deep.D06_PeterWeylCoordRingAndRep
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section
noncomputable section
namespace NonPeriods.CoordH

variable (K : Type*) [Field K] {r : ℕ} (d : Fin r → ℕ)

/-- The coefficient obtained from a row functional and a column vector. -/
def matrixCoeff (i : Fin r) (u v : Fin 2 → K) : CoordH K d :=
  u 0 • (v 0 • block K d i 0 0 + v 1 • block K d i 0 1) +
  u 1 • (v 0 • block K d i 1 0 + v 1 • block K d i 1 1)

/-- Pure-power description of the coefficient spaces for the twisted tensor
products of symmetric powers. In characteristic zero the pure powers span. -/
def coefficientSpace (w : PWWeight r) : Submodule K (CoordH K d) :=
  Submodule.span K (Set.range fun uv : (Fin r → Fin 2 → K) × (Fin r → Fin 2 → K) =>
    tate K d w.b * ∏ i, matrixCoeff K d i (uv.1 i) (uv.2 i) ^ w.a i)

theorem tate_mem (b : ℤ) : tate K d b ∈ coefficientSpace K d ⟨b, fun _ => 0⟩ :=
  Submodule.subset_span ⟨(0,0), by simp⟩

theorem single_power_mem (i : Fin r) (b : ℤ) (m : ℕ) (u v : Fin 2 → K) :
    tate K d b * matrixCoeff K d i u v ^ m ∈ coefficientSpace K d ⟨b, Pi.single i m⟩ := by
  apply Submodule.subset_span
  refine ⟨(fun _ => u, fun _ => v), ?_⟩
  dsimp only
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (by
    intro j _ hj
    rw [Pi.single_eq_of_ne hj, pow_zero]), Pi.single_eq_same]

theorem entry_mem_coeff (i : Fin r) (b : ℤ) (p q : Fin 2) :
    tate K d b * block K d i p q ∈ coefficientSpace K d ⟨b, Pi.single i 1⟩ := by
  have h := single_power_mem K d i b 1 (Pi.single p 1) (Pi.single q 1)
  fin_cases p <;> fin_cases q <;> simpa [matrixCoeff, Pi.single_apply] using h

/-- Polarization expresses the same-column product as a linear combination
of three pure squares in the single symmetric-square coefficient space. -/
theorem product_mem_coeff [CharZero K] (i : Fin r) (b : ℤ) :
    tate K d b * (block K d i 0 0 * block K d i 1 0) ∈
      coefficientSpace K d ⟨b, Pi.single i 2⟩ := by
  let W := coefficientSpace K d ⟨b, Pi.single i 2⟩
  have h (u : Fin 2 → K) := single_power_mem K d i b 2 u ![1,0]
  have h1 := W.sub_mem (W.sub_mem (h ![1,1]) (h ![1,0])) (h ![0,1])
  simp [matrixCoeff] at h1
  apply (W.smul_mem_iff (show (2 : K) ≠ 0 by norm_num)).mp
  rw [two_smul K]
  convert h1 using 1
  ring

variable {K d}

theorem linear_ne_zero (i : Fin r) (a c b e : K)
    (h : a ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0) :
    a • block K d i 0 0 + c • block K d i 1 0 +
    b • block K d i 0 1 + e • block K d i 1 1 ≠ 0 := by
  intro he
  let u : Fin 2 × Fin 2 → K := fun j => !![a,b;c,e] j.1 j.2
  have hz : ∑ j, u j • standard K d i j = 0 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, u, standard]
    rw [← he]
    abel
  have hu := Fintype.linearIndependent_iff.mp (standard_independent K d i) u hz
  exact h.elim (fun ha => ha (hu (0,0))) fun h' => h'.elim (fun hc => hc (hu (1,0)))
    fun h'' => h''.elim (fun hb => hb (hu (0,1))) (fun he' => he' (hu (1,1)))

/-- The Peter–Weyl input is the internal direct sum of the full coefficient
spaces. Occurrence means nonzero projection, transported by generic evaluation.
There are no prescribed values of the support on individual coefficients. -/
structure PeterWeylRule (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
    (occurring : ℂ → Finset (PWWeight r)) : Prop where
  internal : DirectSum.IsInternal (coefficientSpace k d)
  support : ∀ (ev : CoordH k d →ₐ[k] ℂ), ev (s k d) = tPi →
    (∀ i p q, ev (block k d i p q) = A i p q) →
    ∀ (x : CoordH k d) (w : PWWeight r), w ∈ occurring (ev x) ↔
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (coefficientSpace k d)) internal).symm x w ≠ 0

variable {k : Subfield ℂ} {A : Fin r → Mat2 ℂ} {occurring : ℂ → Finset (PWWeight r)}

theorem tPi_unit : IsUnit tPi := by
  rw [isUnit_iff_ne_zero, tPi]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

def periodEval (k : Subfield ℂ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ)
    (h : ∀ i, (A i).det = tPi ^ d i) : CoordH k d →ₐ[k] ℂ :=
  evalAt d tPi A tPi_unit h

@[simp] theorem periodEval_block (h : ∀ i, (A i).det = tPi ^ d i) (i : Fin r) (p q : Fin 2) :
    periodEval k d A h (block k d i p q) = A i p q := evalAt_block i p q

@[simp] theorem periodEval_tate (h : ∀ i, (A i).det = tPi ^ d i) (b : ℤ) :
    periodEval k d A h (tate k d b) = tPi ^ b := by
  let ρ := Units.map (periodEval k d A h).toMonoidHom
  have ht : ρ (unit_s k d).unit = tPi_unit.unit := Units.ext evalAt_s
  have he : ρ ((unit_s k d).unit ^ b) = tPi_unit.unit ^ b := by rw [map_zpow, ht]
  exact (congrArg Units.val he).trans (Units.val_zpow_eq_zpow_val _ _)

namespace PeterWeylRule

variable (pw : PeterWeylRule k d A occurring) (h : ∀ i, (A i).det = tPi ^ d i)
include pw

theorem pure {w : PWWeight r} {x : CoordH k d}
    (hx : x ∈ coefficientSpace k d w) (hn : x ≠ 0) :
    occurring (periodEval k d A h x) = {w} := by
  ext v
  rw [pw.support (periodEval k d A h) evalAt_s (periodEval_block h), Finset.mem_singleton]
  by_cases he : w = v
  · subst v
    rw [pw.internal.ofBijective_coeLinearMap_of_mem hx]
    exact iff_of_true (fun e => hn (congrArg Subtype.val e)) rfl
  · rw [pw.internal.ofBijective_coeLinearMap_of_mem_ne he hx]
    simp [Ne.symm he]

include h

theorem occurring_tPi_zpow (b : ℤ) : occurring (tPi ^ b) = {⟨b, fun _ => 0⟩} := by
  let := domain k d
  simpa only [periodEval_tate] using pw.pure h (tate_mem k d b) (tate_unit k d b).ne_zero

theorem occurring_sym2_col (i : Fin r) (b : ℤ) :
    occurring (tPi ^ b * (A i 0 0 * A i 1 0)) = {⟨b, Pi.single i 2⟩} := by
  let := domain k d
  have hn : block k d i 0 0 * block k d i 1 0 ≠ 0 := (sym_independent k d i).ne_zero 0
  simpa only [map_mul, periodEval_block, periodEval_tate] using
    pw.pure h (product_mem_coeff k d i b) (mul_ne_zero (tate_unit k d b).ne_zero hn)

theorem occurring_linear_entry (i : Fin r) (b : ℤ) (c00 c10 c01 c11 : k)
    (hc : c00 ≠ 0 ∨ c10 ≠ 0 ∨ c01 ≠ 0 ∨ c11 ≠ 0) :
    occurring (tPi ^ b * ((c00 : ℂ) * A i 0 0 + (c10 : ℂ) * A i 1 0 +
      (c01 : ℂ) * A i 0 1 + (c11 : ℂ) * A i 1 1)) = {⟨b, Pi.single i 1⟩} := by
  let := domain k d
  let W := coefficientSpace k d ⟨b, Pi.single i 1⟩
  have hm (c : k) (p q : Fin 2) : tate k d b * (c • block k d i p q) ∈ W := by
    rw [mul_smul_comm]
    exact W.smul_mem c (entry_mem_coeff k d i b p q)
  have he := W.add_mem (W.add_mem (W.add_mem (hm c00 0 0) (hm c10 1 0)) (hm c01 0 1)) (hm c11 1 1)
  rw [← mul_add, ← mul_add, ← mul_add] at he
  have hn := linear_ne_zero (d := d) i c00 c10 c01 c11 hc
  simpa only [map_mul, map_add, AlgHom.commutes, periodEval_tate, periodEval_block, Algebra.smul_def]
    using! pw.pure h he (mul_ne_zero (tate_unit k d b).ne_zero hn)

end PeterWeylRule

end NonPeriods.CoordH
