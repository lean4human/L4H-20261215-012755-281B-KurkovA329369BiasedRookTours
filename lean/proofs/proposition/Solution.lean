import Target
import RookPadding

theorem wishpool_solution : wishpool_target_prop := by
  intro n w hn hw
  have hk : (2*n).log2 ≤ w := by
    rw [Nat.log2_two_mul hn.ne']
    exact Nat.succ_le_of_lt ((Nat.log2_lt hn.ne').mpr hw)
  have hbase : n < 2 ^ (2*n).log2 := by
    rw [Nat.log2_two_mul hn.ne']
    exact (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
  have same (v : ℕ) (hv : (2*n).log2 ≤ v) :
      rookColorCount (rookWordColor n v) = rookColorCount (rookWordColor n ((2*n).log2)) := by
    induction v, hv using Nat.le_induction with
    | base => rfl
    | succ v hv ih =>
      have hpow : n < 2^v := lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide) hv)
      exact (rookWordCount_pad n v hpow).trans ih
  rw [rookWordCount_eq n w hn, same w hk, ← rookColor_word_eq n, rookColorCount_tour n hn]
