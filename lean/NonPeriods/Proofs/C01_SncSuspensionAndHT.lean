-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic

/-!
# C01: SNC Line-Bundle Suspension Idempotents and Hodge–Tate Interval Bookkeeping

Unconditional proofs of:
1. Proposition 2.1 (Steps 2–3): commuting idempotents `e_j` in any ring `R` generate an
   idempotent projector `ε = ∏ (1 - e_j)` annihilating every `e_i` and every `e_i`-fixed element.
2. Proposition 2.2: spectral-sequence Hodge–Tate index shift bounds
   `[q, min(a - r, n - r)] ⊆ [0, min(a, n)] ⊆ [0, n]`.
-/

@[expose] public section

namespace NonPeriods

private lemma list_prod_comm {R : Type*} [Ring R] (l : List R) (x : R)
    (hcomm : ∀ a ∈ l, a * x = x * a) : l.prod * x = x * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a * x = x * a := hcomm a (by simp)
    have ht : t.prod * x = x * t.prod := ih (fun b hb => hcomm b (by simp [hb]))
    simp only [List.prod_cons]
    calc (a * t.prod) * x = a * (t.prod * x) := mul_assoc _ _ _
      _ = a * (x * t.prod) := by rw [ht]
      _ = (a * x) * t.prod := (mul_assoc _ _ _).symm
      _ = (x * a) * t.prod := by rw [ha]
      _ = x * (a * t.prod) := mul_assoc _ _ _

private lemma list_prod_idempotent {R : Type*} [Ring R] (l : List R)
    (hidem : ∀ a ∈ l, a * a = a) (hcomm : ∀ a ∈ l, ∀ b ∈ l, a * b = b * a) :
    l.prod * l.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a * a = a := hidem a (by simp)
    have ht : t.prod * t.prod = t.prod :=
      ih (fun b hb => hidem b (by simp [hb]))
        (fun b hb c hc => hcomm b (by simp [hb]) c (by simp [hc]))
    have hta : t.prod * a = a * t.prod :=
      list_prod_comm t a (fun b hb => hcomm b (by simp [hb]) a (by simp))
    simp only [List.prod_cons]
    calc (a * t.prod) * (a * t.prod)
        = a * (t.prod * a) * t.prod := by simp [mul_assoc]
      _ = a * (a * t.prod) * t.prod := by rw [hta]
      _ = (a * a) * (t.prod * t.prod) := by simp [mul_assoc]
      _ = a * t.prod := by rw [ha, ht]

private lemma list_prod_mul_eq_zero {R : Type*} [Ring R] (l : List R) (y : R)
    (hcomm : ∀ a ∈ l, a * y = y * a) (hkill : ∃ a ∈ l, a * y = 0) :
    l.prod * y = 0 := by
  induction l with
  | nil =>
    rcases hkill with ⟨_, hmem, _⟩
    simp at hmem
  | cons a t ih =>
    simp only [List.prod_cons]
    rcases hkill with ⟨b, hb, hby⟩
    rcases List.mem_cons.mp hb with rfl | hbt
    · have hty : t.prod * y = y * t.prod :=
        list_prod_comm t y (fun c hc => hcomm c (by simp [hc]))
      calc (b * t.prod) * y = b * (t.prod * y) := mul_assoc _ _ _
        _ = b * (y * t.prod) := by rw [hty]
        _ = (b * y) * t.prod := (mul_assoc _ _ _).symm
        _ = 0 * t.prod := by rw [hby]
        _ = 0 := zero_mul _
    · have hty : t.prod * y = 0 :=
        ih (fun c hc => hcomm c (by simp [hc])) ⟨b, hbt, hby⟩
      rw [mul_assoc, hty, mul_zero]

theorem c01_snc_suspension_and_ht_interval_proved :
    (∀ (R : Type*) [Ring R] (c : ℕ) (e : Fin c → R),
      (∀ i, e i * e i = e i) → (∀ i j, e i * e j = e j * e i) →
      let ε : R := ((List.finRange c).map (fun j => 1 - e j)).prod
      ε * ε = ε ∧ (∀ i, ε * e i = 0) ∧ (∀ (i : Fin c) (x : R), e i * x = x → ε * x = 0)) ∧
    (∀ a n r q p' : ℕ, r + q ≤ min a n → p' ≤ min (a - r - q) (n - r - q) →
      q ≤ p' + q ∧ p' + q ≤ min (a - r) (n - r) ∧ p' + q ≤ min a n ∧ p' + q ≤ n) := by
  constructor
  · intro R _ c e hidem hcomm
    dsimp only
    set l : List R := (List.finRange c).map (fun j => 1 - e j)
    have hl_idem : ∀ a ∈ l, a * a = a := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
      rw [sub_mul, one_mul, mul_sub, mul_one, hidem j, sub_self, sub_zero]
    have hl_comm : ∀ a ∈ l, ∀ b ∈ l, a * b = b * a := by
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm i j]
      abel
    have hε_idem : l.prod * l.prod = l.prod := list_prod_idempotent l hl_idem hl_comm
    have hε_kill : ∀ i : Fin c, l.prod * e i = 0 := by
      intro i
      refine list_prod_mul_eq_zero l (e i) ?_ ?_
      · intro a ha
        rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
        rw [sub_mul, mul_sub, one_mul, mul_one, hcomm j i]
      · refine ⟨1 - e i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
        rw [sub_mul, one_mul, hidem i, sub_self]
    refine ⟨hε_idem, hε_kill, ?_⟩
    intro i x hx
    calc l.prod * x = l.prod * (e i * x) := by rw [hx]
      _ = (l.prod * e i) * x := (mul_assoc _ _ _).symm
      _ = 0 * x := by rw [hε_kill i]
      _ = 0 := zero_mul x
  · intro a n r q p' hrq hp'
    omega

end NonPeriods

end
