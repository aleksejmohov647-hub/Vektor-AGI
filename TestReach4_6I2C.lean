-- Файл: TestReach4_6I2C.lean [Часть 1: Решётка, битовые маски, коцепь и полюсные отражения]
namespace CliffordOdd.TestReach4_6I2C

/-- Рабочая размерность пространства без 0 и полюса: `2^n - 2`. -/
def workDim (n : Nat) : Nat := (1 <<< n) - 2

/-- Индекс рабочей решётки `0 .. 2^n - 3` (соответствует маске `x = k + 1`). -/
abbrev WorkIdx (n : Nat) := Fin (workDim n)

/-- Удобный конструктор вершины базы `n = 4` (`workDim 4 = 14`). -/
def wIdx4 (k : Nat) (hk : k < 14 := by decide) : WorkIdx 4 := ⟨k, hk⟩

/-- Маска элемента в решётке `{1, ..., 2^n - 2}`. -/
def toMask {n : Nat} (u : WorkIdx n) : Nat := u.val + 1

/-- Число единичных битов числа `x` в младших `bits` разрядах (структурная рекурсия). -/
def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => ((x >>> b) &&& 1) + popcountBits b x

/-- Вес Хэмминга `popcount(x)` для заданной битовой ширины `n`. -/
def popcount (n x : Nat) : Nat := popcountBits n x

/-- Кубическая коцепь ориентации спинорного произведения для `n ≥ 4`. -/
def cubicCochain {n : Nat} (_hn : 4 ≤ n) (x y : Nat) : Int :=
  if (popcount n (x &&& y) % 2) == 0 then 1 else -1

/-- Отражение индекса `u` по битовой оси `a` (XOR с `2^a`) при попадании результата в `WorkIdx n`. -/
def poleFlip? {n : Nat} (a : Nat) (u : WorkIdx n) : Option (WorkIdx n) :=
  let y := (toMask u) ^^^ (1 <<< a)
  if h : 0 < y ∧ y ≤ workDim n then
    some ⟨y - 1, by omega⟩
  else
    none

-- [Часть 2: Формальная алгебра Ли, взаимно-индуктивные оболочки и комбинаторы переноса]

/-- Базовые элементы формальной алгебры Ли для верификации графа переноса. -/
inductive LieElem (n : Nat) where
  | sym  (u v : WorkIdx n) -- симметрический генератор E_{u,v} + E_{v,u}
  | skew (u v : WorkIdx n) -- кососимметрический генератор E_{u,v} - E_{v,u}
  | diag (u v : WorkIdx n) -- картановский тор E_{u,u} - E_{v,v}
  | unit (u v : WorkIdx n) -- матричная единица E_{u,v}
  deriving DecidableEq, Repr

/-- Симметрический элемент `elemSym u v`. -/
def elemSym {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.sym u v

/-- Диагональный элемент `elemDiag u v`. -/
def elemDiag {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.diag u v

/-- Внедиагональная матричная единица `elemE u v`. -/
def elemE {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.unit u v

/-- Набор начальных генераторов. -/
abbrev GenSet (n : Nat) := LieElem n → Prop

/-- Взаимно-индуктивные предикаты достижимости вращениями (`DyadicSkewReach`)
    и порождения в диадной оболочке Ли (`DyadicLieSpan`). -/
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

-- [Часть 2: Формальная алгебра Ли, взаимно-индуктивные оболочки и комбинаторы переноса]

/-- Базовые элементы формальной алгебры Ли для верификации графа переноса. -/
inductive LieElem (n : Nat) where
  | sym  (u v : WorkIdx n) -- симметрический генератор E_{u,v} + E_{v,u}
  | skew (u v : WorkIdx n) -- кососимметрический генератор E_{u,v} - E_{v,u}
  | diag (u v : WorkIdx n) -- картановский тор E_{u,u} - E_{v,v}
  | unit (u v : WorkIdx n) -- матричная единица E_{u,v}
  deriving DecidableEq, Repr

/-- Симметрический элемент `elemSym u v`. -/
def elemSym {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.sym u v

/-- Диагональный элемент `elemDiag u v`. -/
def elemDiag {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.diag u v

/-- Внедиагональная матричная единица `elemE u v`. -/
def elemE {n : Nat} (u v : WorkIdx n) : LieElem n := LieElem.unit u v

/-- Набор начальных генераторов. -/
abbrev GenSet (n : Nat) := LieElem n → Prop

-- Взаимно-индуктивные предикаты достижимости вращениями и диадной оболочки Ли:
mutual
  /-- Достижимость вращениями `so(2^n - 2)` из порождающего множества `G`. -/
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

  /-- Порождение элемента в диадной оболочке Ли `sl(2^n - 2, ℤ[1/2])`. -/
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

-- === Комбинаторы переноса ===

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

end CliffordOdd.TestReach4_6I2C
