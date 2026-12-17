import RookEquiv
import Target

open Equiv Function

def rookWordColor (n w : ℕ) (x : Fin (w+1)) : Bool :=
  if x.val < w then n.testBit (w - 1 - x.val) else false

noncomputable def rookColorCount {k : ℕ} (color : Fin (k+1) → Bool) : ℕ :=
  Nat.card {p : Perm (Fin (k+1)) // ∀ x, x < p x ↔ color x = true}

theorem rookWordCount_eq (n w : ℕ) (hn : 0 < n) :
    kurkovA329369Rook_sequenceCount n w = rookColorCount (rookWordColor n w) := by
  unfold kurkovA329369Rook_sequenceCount rookColorCount
  rw [ite_eq_right hn.ne']
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro h x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · have hnot : ¬ Fin.last w < p (Fin.last w) := not_lt_of_ge (Fin.le_last _)
      simpa [rookWordColor] using hnot
    · simpa only [rookWordColor, Fin.val_castSucc, i.isLt, ite_true] using h i
  · intro h i
    simpa only [rookWordColor, Fin.val_castSucc, i.isLt, ite_true] using h i.castSucc

theorem rookColorCount_pad {w : ℕ} (short : Fin (w+1) → Bool) (long : Fin (w+2) → Bool)
    (hzero : long 0 = false) (hsucc : ∀ x, long x.succ = short x) :
    rookColorCount long = rookColorCount short := by
  let extend : Perm (Fin (w+1)) → Perm (Fin (w+2)) :=
    fun q => Perm.decomposeFin.symm (0,q)
  have extendZero (q) : extend q 0 = 0 := Perm.decomposeFin_symm_apply_zero _ _
  have extendSucc (q) (x : Fin (w+1)) : extend q x.succ = (q x).succ := by
    simp [extend]
  have preserve (q) : (∀ x, x < extend q x ↔ long x = true) ↔
      (∀ x, x < q x ↔ short x = true) := by
    constructor
    · intro h x
      simpa only [extendSucc, Fin.succ_lt_succ_iff, hsucc] using h x.succ
    · intro h x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [extendZero, hzero]
      · simpa only [extendSucc, Fin.succ_lt_succ_iff, hsucc] using h i
  let padded : {q : Perm (Fin (w+1)) // ∀ x, x < q x ↔ short x = true} →
      {p : Perm (Fin (w+2)) // ∀ x, x < p x ↔ long x = true} :=
    fun q => ⟨extend q, (preserve q).mpr q.property⟩
  have inj : Injective padded := by
    intro a b h
    apply Subtype.ext
    have hh : extend a = extend b := congrArg Subtype.val h
    simpa [extend] using hh
  have surj : Surjective padded := by
    intro p
    let pq := Perm.decomposeFin p.val
    have hp0 : p.val 0 = 0 := by
      have hn : ¬ (0 : Fin (w+2)) < p.val 0 := by simpa [hzero] using (p.property 0)
      exact Fin.le_zero_iff.mp (le_of_not_gt hn)
    have hfirst : pq.1 = 0 := by
      have hback := Perm.decomposeFin_symm_apply_zero pq.1 pq.2
      rw [Prod.eta, Equiv.symm_apply_apply] at hback
      exact hback.symm.trans hp0
    have he : extend pq.2 = p.val := by
      apply Perm.decomposeFin.injective
      change Perm.decomposeFin (Perm.decomposeFin.symm (0,pq.2)) = pq
      rw [Equiv.apply_symm_apply, ← hfirst, Prod.eta]
    have hp : ∀ x, x < extend pq.2 x ↔ long x = true := by
      rw [he]
      exact p.property
    exact ⟨⟨pq.2, (preserve _).mp hp⟩, Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective padded ⟨inj,surj⟩)).symm

theorem rookWordCount_pad (n w : ℕ) (hn : n < 2^w) :
    rookColorCount (rookWordColor n (w+1)) = rookColorCount (rookWordColor n w) := by
  apply rookColorCount_pad
  · simp [rookWordColor, Nat.testBit_lt_two_pow hn]
  · intro x
    have hlt : x.val + 1 < w + 1 ↔ x.val < w := by omega
    have hsub : w + 1 - 1 - (x.val + 1) = w - 1 - x.val := by omega
    simp only [rookWordColor, Fin.val_succ, hlt, hsub]

theorem rookColor_word_eq (n : ℕ) :
    kurkovA329369Rook_blackCell n =
      rookWordColor n ((2*n).log2) := by
  funext x
  have h := Nat.testBit_two_pow_mul_add n (b := 0) (i := 1) (by decide) ((2*n).log2 - x.val)
  have hlt : (2*n).log2 - x.val < 1 ↔ ¬ x.val < (2*n).log2 := by omega
  simp only [Nat.reducePow, Nat.add_zero, Nat.zero_testBit, hlt, ite_not] at h
  have hsub : (2*n).log2 - x.val - 1 = (2*n).log2 - 1 - x.val := by omega
  simpa only [kurkovA329369Rook_blackCell, rookWordColor, hsub] using h

theorem rookColorCount_tour (n : ℕ) (hn : 0 < n) :
    rookColorCount (kurkovA329369Rook_blackCell n) =
      kurkovA329369Rook_tourCount n hn := by
  exact Nat.card_congr (Equiv.subtypeEquiv (rookTourEquiv ((2*n).log2))
    (rookTour_color_iff (kurkovA329369Rook_blackCell n)))
