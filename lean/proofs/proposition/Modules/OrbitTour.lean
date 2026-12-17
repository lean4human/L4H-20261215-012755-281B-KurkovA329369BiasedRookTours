import OrbitOrder

open Equiv Function

noncomputable def rookOrderKey {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    Aᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual (rookOrbitMin p x), rookOrbitIndex p x)

theorem rookOrderKey_injective {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) :
    Injective (rookOrderKey p) := by
  intro x y h
  have hp := Prod.mk.inj (congrArg ofLex h)
  have hm := OrderDual.toDual.injective hp.1
  calc
    x = (p ^ rookOrbitIndex p x) (rookOrbitMin p x) := (rookOrbitIndex_apply p x).symm
    _ = (p ^ rookOrbitIndex p y) (rookOrbitMin p y) := by rw [hm, hp.2]
    _ = y := rookOrbitIndex_apply p y

theorem rookOrderKey_lt {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x y : A) :
    rookOrderKey p x < rookOrderKey p y ↔
      rookOrbitMin p y < rookOrbitMin p x ∨
        rookOrbitMin p x = rookOrbitMin p y ∧ rookOrbitIndex p x < rookOrbitIndex p y := by
  rw [rookOrderKey, rookOrderKey, Prod.Lex.toLex_lt_toLex]
  rfl

noncomputable def rookTour {k : ℕ} (p : Perm (Fin k)) : Perm (Fin k) :=
  let order := LinearOrder.lift' (rookOrderKey p) (rookOrderKey_injective p)
  (@Fintype.orderIsoFinOfCardEq (Fin k) order _ k (Fintype.card_fin k)).toEquiv

theorem rookTour_order {k : ℕ} (p : Perm (Fin k)) (x y : Fin k) :
    (rookTour p).symm x < (rookTour p).symm y ↔ rookOrderKey p x < rookOrderKey p y := by
  let order := LinearOrder.lift' (rookOrderKey p) (rookOrderKey_injective p)
  let f := @Fintype.orderIsoFinOfCardEq (Fin k) order _ k (Fintype.card_fin k)
  let inv := @OrderIso.symm (Fin k) (Fin k) inferInstance order.toLE f
  exact @OrderIso.lt_iff_lt (Fin k) (Fin k) order.toPreorder inferInstance inv x y

theorem rookOrder_record {A : Type*} [Fintype A] [LinearOrder A] (p : Perm A) (x : A) :
    x = rookOrbitMin p x ↔ ∀ y, rookOrderKey p y < rookOrderKey p x → x < y := by
  have hm : rookOrbitMin p (rookOrbitMin p x) = rookOrbitMin p x :=
    rookOrbitMin_eq_iff.mpr (rookOrbitMin_mem p x).symm
  constructor
  · intro hx y hy
    rcases (rookOrderKey_lt p y x).mp hy with h | ⟨_, h⟩
    · exact hx.trans_lt (h.trans_le (rookOrbitMin_le (Perm.SameCycle.refl p y)))
    · rw [(rookOrbitIndex_eq_zero p x).mpr hx] at h
      exact (Nat.not_lt_zero _ h).elim
  · intro h
    by_contra hn
    have hidx := Nat.pos_of_ne_zero (fun hz => hn ((rookOrbitIndex_eq_zero p x).mp hz))
    have hminidx : rookOrbitIndex p (rookOrbitMin p x) = 0 :=
      (rookOrbitIndex_eq_zero p _).mpr hm.symm
    have hbefore : rookOrderKey p (rookOrbitMin p x) < rookOrderKey p x :=
      (rookOrderKey_lt p _ _).mpr (Or.inr ⟨hm, by simpa [hminidx] using hidx⟩)
    exact (not_lt_of_ge (rookOrbitMin_le (Perm.SameCycle.refl p x))) (h _ hbefore)
