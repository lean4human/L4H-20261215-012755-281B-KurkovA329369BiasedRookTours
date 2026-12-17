import OrbitTour

open Equiv Function

theorem rookTour_record {k : ℕ} (p : Perm (Fin k)) (x : Fin k) :
    x = rookOrbitMin p x ↔ ∀ y, (rookTour p).symm y < (rookTour p).symm x → x < y := by
  simp_rw [rookTour_order]
  exact rookOrder_record p x

theorem rookTour_min_relation {k : ℕ} (p : Perm (Fin k)) (x : Fin k) :
    let m := rookOrbitMin p x
    m = rookOrbitMin p m ∧
      (rookTour p).symm m ≤ (rookTour p).symm x ∧
      ∀ z, z = rookOrbitMin p z → (rookTour p).symm z ≤ (rookTour p).symm x →
        (rookTour p).symm z ≤ (rookTour p).symm m := by
  let m := rookOrbitMin p x
  have hm : rookOrbitMin p m = m := rookOrbitMin_eq_iff.mpr (rookOrbitMin_mem p x).symm
  have hzero : rookOrbitIndex p m = 0 := (rookOrbitIndex_eq_zero _ _).mpr hm.symm
  refine ⟨hm.symm, ?_, fun z hz hzx => ?_⟩
  · by_cases h : m = x
    · exact le_of_eq (congrArg (rookTour p).symm h)
    · have hx : 0 < rookOrbitIndex p x := Nat.pos_of_ne_zero
        (fun he => h ((rookOrbitIndex_eq_zero _ _).mp he).symm)
      exact le_of_lt ((rookTour_order p m x).mpr ((rookOrderKey_lt p m x).mpr
        (Or.inr ⟨hm, by simpa only [hzero] using hx⟩)))
  · rcases lt_trichotomy z m with hlt | heq | hgt
    · have ho : rookOrderKey p x < rookOrderKey p z :=
        (rookOrderKey_lt p x z).mpr (Or.inl (hz.symm.trans_lt hlt))
      exact (not_lt_of_ge hzx ((rookTour_order _ _ _).mpr ho)).elim
    · exact le_of_eq (congrArg (rookTour p).symm heq)
    · exact le_of_lt ((rookTour_order p z m).mpr ((rookOrderKey_lt p z m).mpr
        (Or.inl (hm.trans_lt (hgt.trans_le (le_of_eq hz))))))

theorem rookTour_min_eq_of_eq {k : ℕ} {p q : Perm (Fin k)}
    (h : rookTour p = rookTour q) (x : Fin k) :
    rookOrbitMin p x = rookOrbitMin q x := by
  have hr (z : Fin k) : z = rookOrbitMin p z ↔ z = rookOrbitMin q z := by
    rw [rookTour_record, rookTour_record, h]
  obtain ⟨hp, hpBefore, hpLatest⟩ := rookTour_min_relation p x
  obtain ⟨hq, hqBefore, hqLatest⟩ := rookTour_min_relation q x
  apply (rookTour p).symm.injective
  apply le_antisymm
  · rw [h]
    apply hqLatest _ ((hr _).mp hp)
    simpa only [h] using hpBefore
  · exact hpLatest _ ((hr _).mpr hq) (by simpa only [h] using hqBefore)

theorem rookTour_key_adjacent {k : ℕ} (p : Perm (Fin (k+1))) (i : Fin k)
    (z : Fin (k+1)) :
    ¬ (rookOrderKey p (rookTour p i.castSucc) < rookOrderKey p z ∧
       rookOrderKey p z < rookOrderKey p (rookTour p i.succ)) := by
  intro ⟨ha, hb⟩
  have h1 := (rookTour_order p _ _).mpr ha
  have h2 := (rookTour_order p _ _).mpr hb
  simp only [Equiv.symm_apply_apply, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
  omega

theorem rookTour_last {k : ℕ} (p : Perm (Fin (k+1))) :
    let x := rookTour p (Fin.last k)
    p x = rookOrbitMin p x := by
  let x := rookTour p (Fin.last k)
  by_contra h
  have hkey : rookOrderKey p x < rookOrderKey p (p x) :=
    (rookOrderKey_lt p x (p x)).mpr (Or.inr
      ⟨(rookOrbitMin_apply p x).symm, by rw [rookOrbitIndex_successor p x h]; omega⟩)
  have ho := (rookTour_order p x (p x)).mpr hkey
  simp only [x, Equiv.symm_apply_apply] at ho
  exact (not_lt_of_ge (Fin.le_last _)) ho

theorem rookTour_step {k : ℕ} (p : Perm (Fin (k+1))) (i : Fin k) :
    let x := rookTour p i.castSucc
    let y := rookTour p i.succ
    p x = if y = rookOrbitMin p y then rookOrbitMin p x else y := by
  let x := rookTour p i.castSucc
  let y := rookTour p i.succ
  change p x = if y = rookOrbitMin p y then rookOrbitMin p x else y
  have hxy : rookOrderKey p x < rookOrderKey p y :=
    (rookTour_order p x y).mp (by simp [x, y])
  have adjacent (z : Fin (k+1)) := rookTour_key_adjacent p i z
  by_cases wrap : p x = rookOrbitMin p x
  · have hsplit : rookOrbitMin p y < rookOrbitMin p x := by
      rcases (rookOrderKey_lt p x y).mp hxy with h | ⟨hm, hi⟩
      · exact h
      · exact (not_lt_of_ge (rookOrbitIndex_last p x wrap (rookOrbitMin_eq_iff.mp hm)) hi).elim
    have hrecord : y = rookOrbitMin p y := by
      by_contra h
      let z := rookOrbitMin p y
      have hz : rookOrbitMin p z = rookOrbitMin p y :=
        rookOrbitMin_eq_iff.mpr (rookOrbitMin_mem p y).symm
      have hzi : rookOrbitIndex p z = 0 := (rookOrbitIndex_eq_zero p z).mpr hz.symm
      have hyi : 0 < rookOrbitIndex p y :=
        Nat.pos_of_ne_zero (fun h0 => h ((rookOrbitIndex_eq_zero p y).mp h0))
      exact adjacent z ⟨(rookOrderKey_lt p x z).mpr (Or.inl (hz.trans_lt hsplit)),
        (rookOrderKey_lt p z y).mpr (Or.inr ⟨hz, hzi ▸ hyi⟩)⟩
    rw [ite_eq_left hrecord]
    exact wrap
  · have hm := rookOrbitMin_apply p x
    have hs := rookOrbitIndex_successor p x wrap
    have hxp : rookOrderKey p x < rookOrderKey p (p x) :=
      (rookOrderKey_lt p x (p x)).mpr (Or.inr ⟨hm.symm, by omega⟩)
    have hpy : p x = y := by
      rcases lt_trichotomy (rookOrderKey p (p x)) (rookOrderKey p y) with h | h | h
      · exact (adjacent (p x) ⟨hxp, h⟩).elim
      · exact rookOrderKey_injective p h
      · exfalso
        rcases (rookOrderKey_lt p x y).mp hxy with h₁ | ⟨h₁, hi₁⟩ <;>
          rcases (rookOrderKey_lt p y (p x)).mp h with h₂ | ⟨h₂, hi₂⟩
        · exact (not_lt_of_ge (le_of_lt h₁)) (hm ▸ h₂)
        · exact (ne_of_lt h₁) (h₂.trans hm)
        · exact (ne_of_lt h₂) (hm.trans h₁)
        · omega
    have hrecord : y ≠ rookOrbitMin p y := by
      rw [← hpy, hm]
      exact wrap
    rw [ite_eq_right hrecord]
    exact hpy
