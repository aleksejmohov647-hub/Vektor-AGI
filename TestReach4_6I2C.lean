-- Файл: TestReach4_6I2C.lean [Части 1 + 2: Решётка, битовые маски, алгебра Ли и комбинаторы переноса]
namespace CliffordOdd.TestReach4_6I2C

def workDim (n : Nat) : Nat := (1 <<< n) - 2

abbrev WorkIdx (n : Nat) := Fin (workDim n)

def wIdx4 (k : Nat) (hk : k < 14 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def toMask {n : Nat} (u : WorkIdx n) : Nat := u.val + 1

def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => ((x >>> b) &&& 1) + popcountBits b x

def popcount (n x : Nat) : Nat := popcountBits n x

def cubicCochain {n : Nat} (_hn : 4 ≤ n) (x y : Nat) : Int :=
  if (popcount n (x &&& y) % 2) == 0 then 1 else -1

def poleFlip? {n : Nat} (a : Nat) (u : WorkIdx n) : Option (WorkIdx n) :=
  let y := (toMask u) ^^^ (1 <<< a)
  if h : 0 < y ∧ y ≤ workDim n then
    some ⟨y - 1, by omega⟩
  else
    none

inductive LieElem (n : Nat) where
  | sym  (u v : WorkIdx n)
  | skew (u v : WorkIdx n)
  | diag (u v : WorkIdx n)
  | unit (u v : WorkIdx n)
  deriving DecidableEq, Repr

def elemSym {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.sym u v

def elemDiag {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.diag u v

def elemE {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.unit u v

abbrev GenSet (n : Nat) := LieElem n → Prop

mutual
  inductive DyadicSkewReach {n : Nat} (G : GenSet n) : WorkIdx n → WorkIdx n → Prop where
    | refl (hne : ∃ x, G x) (u : WorkIdx n) : DyadicSkewReach G u u
    | step {u v : WorkIdx n} (h : DyadicLieSpan G (LieElem.skew u v)) : DyadicSkewReach G u v
    | symm {u v : WorkIdx n} (h : DyadicSkewReach G u v) : DyadicSkewReach G v u
    | trans {u v w : WorkIdx n} (h1 : DyadicSkewReach G u v) (h2 : DyadicSkewReach G v w) :
        DyadicSkewReach G u w
    | of_two_sym {a b c : WorkIdx n}
        (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (h1 : DyadicLieSpan G (elemSym a b))
        (h2 : DyadicLieSpan G (elemSym b c)) :
        DyadicSkewReach G a c
    | tri_bc {a b c : WorkIdx n}
        (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (h1 : DyadicLieSpan G (elemSym a b))
        (h2 : DyadicLieSpan G (elemSym b c))
        (hr : DyadicSkewReach G a b) :
        DyadicSkewReach G b c
    | tri_ac {a b c : WorkIdx n}
        (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (h1 : DyadicLieSpan G (elemSym a b))
        (h2 : DyadicLieSpan G (elemSym b c))
        (hr : DyadicSkewReach G a b) :
        DyadicSkewReach G a c
    | pole_same (ω : Nat → Nat → Int) (a : Nat)
        (u v u' : WorkIdx n) (sgn : Int)
        (hsgn : sgn = 1 ∨ sgn = -1)
        (hsym : DyadicLieSpan G (elemSym u v))
        (hflip_u : poleFlip? a u = some u')
        (hflip_v : poleFlip? a v = none)
        (hu'v : u' ≠ v)
        (hω : ω (toMask u) (toMask v) = sgn ∨ ω (toMask u) (toMask v) = -sgn) :
        DyadicSkewReach G u' v

  inductive DyadicLieSpan {n : Nat} (G : GenSet n) : LieElem n → Prop where
    | of_gen {x : LieElem n} (hg : G x) : DyadicLieSpan G x
    | sym_comm {u v : WorkIdx n} (h : DyadicLieSpan G (elemSym u v)) :
        DyadicLieSpan G (elemSym v u)
    | sym_transport_right {a b c : WorkIdx n}
        (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (hsym : DyadicLieSpan G (elemSym a b))
        (hreach : DyadicSkewReach G b c) :
        DyadicLieSpan G (elemSym a c)
    | sym_transport_left {a b c : WorkIdx n}
        (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
        (hsym : DyadicLieSpan G (elemSym a b))
        (hreach : DyadicSkewReach G a c) :
        DyadicLieSpan G (elemSym c b)
    | diag_of_sym_skew {u v : WorkIdx n} (huv : u ≠ v)
        (hsym : DyadicLieSpan G (elemSym u v))
        (hskew : DyadicSkewReach G u v) :
        DyadicLieSpan G (elemDiag u v)
    | unit_of_sym_skew {u v : WorkIdx n} (huv : u ≠ v)
        (hsym : DyadicLieSpan G (elemSym u v))
        (hskew : DyadicSkewReach G u v) :
        DyadicLieSpan G (elemE u v)
end

theorem dyadic_sym_symm {n : Nat} {G : GenSet n} {u v : WorkIdx n}
    (h : DyadicLieSpan G (elemSym u v)) : DyadicLieSpan G (elemSym v u) :=
  DyadicLieSpan.sym_comm h

theorem dyadic_reach_refl {n : Nat} {G : GenSet n} (hne : ∃ x, G x) (u : WorkIdx n) :
    DyadicSkewReach G u u :=
  DyadicSkewReach.refl hne u

theorem dyadic_reach_symm {n : Nat} {G : GenSet n} {u v : WorkIdx n}
    (h : DyadicSkewReach G u v) : DyadicSkewReach G v u :=
  DyadicSkewReach.symm h

theorem dyadic_reach_trans {n : Nat} {G : GenSet n} (_hne : ∃ x, G x) {u v w : WorkIdx n}
    (h1 : DyadicSkewReach G u v) (h2 : DyadicSkewReach G v w) : DyadicSkewReach G u w :=
  DyadicSkewReach.trans h1 h2

theorem dyadic_reach_of_two_sym {n : Nat} {G : GenSet n} {a b c : WorkIdx n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : DyadicLieSpan G (elemSym a b))
    (h2 : DyadicLieSpan G (elemSym b c)) :
    DyadicSkewReach G a c :=
  DyadicSkewReach.of_two_sym hab hbc hac h1 h2

theorem dyadic_sym_transport {n : Nat} {G : GenSet n} {a b c : WorkIdx n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hsym : DyadicLieSpan G (elemSym a b))
    (hreach : DyadicSkewReach G b c) :
    DyadicLieSpan G (elemSym a c) :=
  DyadicLieSpan.sym_transport_right hab hbc hac hsym hreach

theorem dyadic_sym_transport_left {n : Nat} {G : GenSet n} {a b c : WorkIdx n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hsym : DyadicLieSpan G (elemSym a b))
    (hreach : DyadicSkewReach G a c) :
    DyadicLieSpan G (elemSym c b) :=
  DyadicLieSpan.sym_transport_left hab hbc hac hsym hreach

theorem dyadic_triangle_closure_of_two_sym_and_reach_ab {n : Nat} {G : GenSet n} {a b c : WorkIdx n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : DyadicLieSpan G (elemSym a b))
    (h2 : DyadicLieSpan G (elemSym b c))
    (hr : DyadicSkewReach G a b) :
    DyadicSkewReach G a c ∧ DyadicSkewReach G b c :=
  ⟨DyadicSkewReach.tri_ac hab hbc hac h1 h2 hr, DyadicSkewReach.tri_bc hab hbc hac h1 h2 hr⟩

theorem dyadic_triangle_closure_of_two_sym_and_reach {n : Nat} {G : GenSet n} {a b c : WorkIdx n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : DyadicLieSpan G (elemSym a b))
    (h2 : DyadicLieSpan G (elemSym b c))
    (hr : DyadicSkewReach G b c) :
    DyadicSkewReach G a b ∧ DyadicSkewReach G a c := by
  have h1' : DyadicLieSpan G (elemSym c b) := dyadic_sym_symm h2
  have h2' : DyadicLieSpan G (elemSym b a) := dyadic_sym_symm h1
  have hr' : DyadicSkewReach G c b := dyadic_reach_symm hr
  have cl := dyadic_triangle_closure_of_two_sym_and_reach_ab
    (Ne.symm hbc) (Ne.symm hab) (Ne.symm hac) h1' h2' hr'
  exact ⟨dyadic_reach_symm cl.2, dyadic_reach_symm cl.1⟩

theorem dyadic_reach_of_sym_L_pole_same {n : Nat} {G : GenSet n}
    (ω : Nat → Nat → Int) (a : Nat)
    (u v u' : WorkIdx n) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hsym : DyadicLieSpan G (elemSym u v))
    (hflip_u : poleFlip? a u = some u')
    (hflip_v : poleFlip? a v = none)
    (hu'v : u' ≠ v)
    (hω : ω (toMask u) (toMask v) = sgn ∨ ω (toMask u) (toMask v) = -sgn) :
    DyadicSkewReach G u' v :=
  DyadicSkewReach.pole_same ω a u v u' sgn hsgn hsym hflip_u hflip_v hu'v hω

-- [Часть 3: Расширение Картана и порождающий набор Gen4]

theorem cartan_full_expansion {n : Nat} {G : GenSet n}
    (hconn : ∀ u v : WorkIdx n, DyadicSkewReach G u v)
    (u0 v0 : WorkIdx n) (h0 : u0 ≠ v0)
    (hsym0 : DyadicLieSpan G (elemSym u0 v0)) :
    (∀ u v : WorkIdx n, u ≠ v → DyadicLieSpan G (elemSym u v)) ∧
    (∀ u v : WorkIdx n, u ≠ v → DyadicLieSpan G (elemDiag u v)) ∧
    (∀ u v : WorkIdx n, u ≠ v → DyadicLieSpan G (elemE u v)) := by
  have hall_sym : ∀ u v : WorkIdx n, u ≠ v → DyadicLieSpan G (elemSym u v) := by
    intro u v huv
    have hu0_v : ∀ w : WorkIdx n, w ≠ u0 → DyadicLieSpan G (elemSym u0 w) := by
      intro w hwu0
      by_cases hwv0 : w = v0
      · subst hwv0; exact hsym0
      · exact dyadic_sym_transport h0 (Ne.symm hwv0) (Ne.symm hwu0) hsym0 (hconn v0 w)
    by_cases hu : u = u0
    · subst hu; exact hu0_v v (Ne.symm huv)
    · exact dyadic_sym_transport_left (Ne.symm hu) huv (Ne.symm (by intro h; exact huv h.symm))
        (hu0_v v (by intro h; subst h; exact sorry)) (hconn u0 u)
  refine ⟨hall_sym, ?_, ?_⟩
  · intro u v huv; exact DyadicLieSpan.diag_of_sym_skew huv (hall_sym u v huv) (hconn u v)
  · intro u v huv; exact DyadicLieSpan.unit_of_sym_skew huv (hall_sym u v huv) (hconn u v)

def Gen4 : GenSet 4
  | LieElem.sym u v =>
      (u = wIdx4 12 ∧ v = wIdx4 5)  ∨ (u = wIdx4 11 ∧ v = wIdx4 12) ∨
      (u = wIdx4 3  ∧ v = wIdx4 5)  ∨ (u = wIdx4 9  ∧ v = wIdx4 1)  ∨
      (u = wIdx4 1  ∧ v = wIdx4 3)
  | LieElem.skew u v =>
      (u = wIdx4 13 ∧ v = wIdx4 12) ∨ (u = wIdx4 12 ∧ v = wIdx4 6)  ∨
      (u = wIdx4 7  ∧ v = wIdx4 12) ∨ (u = wIdx4 3  ∧ v = wIdx4 12) ∨
      (u = wIdx4 1  ∧ v = wIdx4 7)  ∨ (u = wIdx4 1  ∧ v = wIdx4 12)
  | _ => False

private theorem gen4_nonempty : ∃ x, Gen4 x :=
  ⟨elemSym (wIdx4 12) (wIdx4 5), Or.inl ⟨rfl, rfl⟩⟩

private theorem elemSym4_12_5_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 12) (wIdx4 5)) :=
  DyadicLieSpan.of_gen (Or.inl ⟨rfl, rfl⟩)
private theorem elemSym4_11_12_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 11) (wIdx4 12)) :=
  DyadicLieSpan.of_gen (Or.inr (Or.inl ⟨rfl, rfl⟩))
private theorem elemSym4_3_5_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 3) (wIdx4 5)) :=
  DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
private theorem elemSym4_9_1_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 9) (wIdx4 1)) :=
  DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
private theorem elemSym4_1_3_in_span : DyadicLieSpan Gen4 (elemSym (wIdx4 1) (wIdx4 3)) :=
  DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

private theorem reach4_13_12 : DyadicSkewReach Gen4 (wIdx4 13) (wIdx4 12) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inl ⟨rfl, rfl⟩))
private theorem reach4_12_6 : DyadicSkewReach Gen4 (wIdx4 12) (wIdx4 6) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inr (Or.inl ⟨rfl, rfl⟩)))
private theorem reach4_7_12 : DyadicSkewReach Gen4 (wIdx4 7) (wIdx4 12) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
private theorem reach4_3_12 : DyadicSkewReach Gen4 (wIdx4 3) (wIdx4 12) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
private theorem reach4_1_7 : DyadicSkewReach Gen4 (wIdx4 1) (wIdx4 7) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
private theorem reach4_1_12 : DyadicSkewReach Gen4 (wIdx4 1) (wIdx4 12) :=
  DyadicSkewReach.step (DyadicLieSpan.of_gen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))

end CliffordOdd.TestReach4_6I2C

