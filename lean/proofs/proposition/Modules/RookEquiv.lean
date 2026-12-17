import TourRecovery

open Equiv Function

theorem rookTour_injective (k : ℕ) : Injective (@rookTour (k+1)) := by
  intro p q h
  have hm (x : Fin (k+1)) := rookTour_min_eq_of_eq h x
  ext x
  obtain ⟨j, rfl⟩ := (rookTour p).surjective x
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hp := rookTour_last p
    have hq := rookTour_last q
    dsimp only at hp hq
    rw [h] at hp
    rw [h, hp, hq, hm]
  · have hp := rookTour_step p i
    have hq := rookTour_step q i
    dsimp only at hp hq
    rw [hm, hm, h] at hp
    rw [h, hp, hq]

theorem rookTour_step_lt {k : ℕ} (p : Perm (Fin (k+1))) (i : Fin k) :
    let x := rookTour p i.castSucc
    let y := rookTour p i.succ
    x < p x ↔ x < y := by
  let x := rookTour p i.castSucc
  let y := rookTour p i.succ
  change x < p x ↔ x < y
  have step : p x = if y = rookOrbitMin p y then rookOrbitMin p x else y :=
    rookTour_step p i
  by_cases hr : y = rookOrbitMin p y
  · have hmin := rookOrbitMin_le (Perm.SameCycle.refl p x)
    have hyx : y < x := (rookTour_record p y).mp hr x (by simp [x, y])
    rw [step, ite_eq_left hr]
    exact iff_of_false (not_lt_of_ge hmin) (not_lt_of_ge hyx.le)
  · rw [step, ite_eq_right hr]

noncomputable def rookTourEquiv (k : ℕ) : Perm (Perm (Fin (k+1))) :=
  Equiv.ofBijective rookTour ⟨rookTour_injective k,
    Finite.surjective_of_injective (rookTour_injective k)⟩

theorem rookTour_color_iff {k : ℕ} (color : Fin (k+1) → Bool) (p : Perm (Fin (k+1))) :
    (∀ x, x < p x ↔ color x = true) ↔
      color (rookTour p (Fin.last k)) = false ∧
      ∀ i : Fin k, if color (rookTour p i.castSucc) then
          rookTour p i.castSucc < rookTour p i.succ
        else rookTour p i.succ < rookTour p i.castSucc := by
  have hlast : ¬ rookTour p (Fin.last k) < p (rookTour p (Fin.last k)) := by
    have he : p (rookTour p (Fin.last k)) = rookOrbitMin p (rookTour p (Fin.last k)) :=
      rookTour_last p
    rw [he]
    exact not_lt_of_ge (rookOrbitMin_le (Perm.SameCycle.refl p _))
  have hne (i : Fin k) : rookTour p i.castSucc ≠ rookTour p i.succ :=
    fun h => (ne_of_lt Fin.castSucc_lt_succ) ((rookTour p).injective h)
  constructor
  · intro hp
    refine ⟨Bool.eq_false_iff.mpr (fun h => hlast ((hp _).mpr h)), fun i => ?_⟩
    have h := (rookTour_step_lt p i).symm.trans (hp _)
    split
    · rename_i hc
      exact h.mpr hc
    · rename_i hc
      exact lt_of_le_of_ne (le_of_not_gt (fun hlt => hc (h.mp hlt))) (hne i).symm
  · rintro ⟨hl, hs⟩ x
    obtain ⟨j, rfl⟩ := (rookTour p).surjective x
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact iff_of_false hlast (by rw [hl]; decide)
    · have hi : rookTour p i.castSucc < p (rookTour p i.castSucc) ↔
          rookTour p i.castSucc < rookTour p i.succ := rookTour_step_lt p i
      rw [hi]
      specialize hs i
      split at hs
      · rename_i h
        exact iff_of_true hs h
      · rename_i h
        exact iff_of_false (not_lt_of_ge hs.le) h
