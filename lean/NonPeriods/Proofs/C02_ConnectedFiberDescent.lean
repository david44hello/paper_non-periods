-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# C02: Connected-Kernel Group Criterion and Connected-Fiber Descent Cores

Unconditional algebraic proofs of the cores of Lemma 3.2 and Lemma 3.3:
1. Connected-kernel group criterion (`φ.ker = ⊥`) and degree-1 cocharacter section (`n = 1`).
2. Field-theoretic descent under relative algebraic closure.
3. Faithfully flat regularity descent on principal ideals via
   `Ideal.comap_map_eq_self_of_faithfullyFlat`.
-/

@[expose] public section

namespace NonPeriods

theorem c02_connected_fiber_descent_proved :
    (∀ (G H Q : Type*) [Group G] [Group H] [Group Q] (φ : G →* H) (sH : H →* Q)
      (D : Subgroup G),
      (∀ d ∈ D, φ d = 1 → d = 1) → (∀ g : G, sH (φ g) = 1 → g ∈ D) →
      φ.ker = ⊥) ∧
    (∀ (n : ℕ) (k : ℤ), (n : ℤ) * k = 1 → n = 1) ∧
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L],
      (∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)) →
      ∀ F : L, IsAlgebraic K F → ∃! f : K, algebraMap K L f = F) ∧
    (∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
      (a b : R), (∃ s : S, algebraMap R S a = algebraMap R S b * s) → ∃ r : R, a = b * r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H Q _ _ _ φ sH D hinj hker
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
    refine ⟨fun hφ => ?_, fun hg => by rw [hg, map_one]⟩
    have hgD : g ∈ D := hker g (by rw [hφ, map_one])
    exact hinj g hgD hφ
  · intro n k hnk
    have h1 := Int.eq_one_or_neg_one_of_mul_eq_one hnk
    omega
  · intro K L _ _ _ hclosed F hF
    rcases hclosed F hF with ⟨f, hf⟩
    exact ⟨f, hf, fun f' hf' => (algebraMap K L).injective (hf'.trans hf.symm)⟩
  · intro R S _ _ _ _ a b ⟨s, hs⟩
    have hmem_map : algebraMap R S a ∈ (Ideal.span ({b} : Set R)).map (algebraMap R S) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      exact ⟨s, hs⟩
    have hmem_comap : a ∈ ((Ideal.span ({b} : Set R)).map (algebraMap R S)).comap (algebraMap R S) :=
      Ideal.mem_comap.mpr hmem_map
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem_comap
    exact Ideal.mem_span_singleton.mp hmem_comap

end NonPeriods

end
