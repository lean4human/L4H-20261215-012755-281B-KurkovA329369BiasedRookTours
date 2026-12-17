import Mathlib

open Equiv Function

noncomputable def rookOrbitMin {A : Type*} [Fintype A] [LinearOrder A]
    (p : Perm A) (x : A) : A := by
  classical
  exact (Finset.univ.filter (p.SameCycle x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl p x⟩⟩

theorem rookOrbitMin_mem {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    p.SameCycle x (rookOrbitMin p x) := by
  classical
  unfold rookOrbitMin
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem rookOrbitMin_le {A : Type*} [Fintype A] [LinearOrder A] {p : Perm A} {x y : A}
    (h : p.SameCycle x y) : rookOrbitMin p x ≤ y := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem rookOrbitMin_eq_iff {A : Type*} [Fintype A] [LinearOrder A] {p : Perm A} {x y : A} :
    rookOrbitMin p x = rookOrbitMin p y ↔ p.SameCycle x y := by
  constructor
  · intro h
    exact (rookOrbitMin_mem p x).trans (h ▸ (rookOrbitMin_mem p y)).symm
  · intro h
    exact le_antisymm (rookOrbitMin_le (h.trans (rookOrbitMin_mem p y)))
      (rookOrbitMin_le (h.symm.trans (rookOrbitMin_mem p x)))

noncomputable def rookOrbitIndex {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    ℕ := by
  classical
  exact Nat.find (rookOrbitMin_mem p x).symm.exists_nat_pow_eq

theorem rookOrbitIndex_apply {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    (p ^ rookOrbitIndex p x) (rookOrbitMin p x) = x := by
  classical
  exact Nat.find_spec (rookOrbitMin_mem p x).symm.exists_nat_pow_eq

theorem rookOrbitIndex_le {A : Type*} [Fintype A] [LinearOrder A]
    {p : Perm A} {x : A} {i : ℕ} (h : (p ^ i) (rookOrbitMin p x) = x) :
    rookOrbitIndex p x ≤ i := by
  classical
  exact Nat.find_min' (rookOrbitMin_mem p x).symm.exists_nat_pow_eq h

theorem rookOrbitIndex_eq_zero {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    rookOrbitIndex p x = 0 ↔ x = rookOrbitMin p x := by
  constructor
  · intro h
    simpa [h] using (rookOrbitIndex_apply p x).symm
  · intro h
    exact Nat.eq_zero_of_le_zero (rookOrbitIndex_le (p := p) (i := 0) (by simpa using h.symm))

theorem rookOrbitMin_apply {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    rookOrbitMin p (p x) = rookOrbitMin p x :=
  rookOrbitMin_eq_iff.mpr (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl p x))

theorem rookOrbitIndex_successor {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A)
    (h : p x ≠ rookOrbitMin p x) : rookOrbitIndex p (p x) = rookOrbitIndex p x + 1 := by
  have upper : rookOrbitIndex p (p x) ≤ rookOrbitIndex p x + 1 := by
    apply rookOrbitIndex_le
    rw [rookOrbitMin_apply, pow_succ', Perm.mul_apply, rookOrbitIndex_apply]
  have hn : rookOrbitIndex p (p x) ≠ 0 := by
    simpa [rookOrbitIndex_eq_zero, rookOrbitMin_apply] using h
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hprev : (p ^ j) (rookOrbitMin p x) = x := by
    apply p.injective
    have he := rookOrbitIndex_apply p (p x)
    rwa [hj, rookOrbitMin_apply, pow_succ', Perm.mul_apply] at he
  have lower := rookOrbitIndex_le hprev
  omega

theorem rookOrbitIndex_last {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A)
    (h : p x = rookOrbitMin p x) {y : A} (hxy : p.SameCycle x y) :
    rookOrbitIndex p y ≤ rookOrbitIndex p x := by
  by_contra! hlate
  have he : (p ^ (rookOrbitIndex p x + 1)) (rookOrbitMin p x) = rookOrbitMin p x := by
    rw [pow_succ', Perm.mul_apply, rookOrbitIndex_apply, h]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show rookOrbitIndex p x + 1 ≤ rookOrbitIndex p y by omega)
  have hm := rookOrbitMin_eq_iff.mpr hxy
  have hv := rookOrbitIndex_apply p y
  rw [← hm, hj, add_comm, pow_add, Perm.mul_apply, he, hm] at hv
  have hlo := rookOrbitIndex_le hv
  omega
