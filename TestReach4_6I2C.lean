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

end CliffordOdd.TestReach4_6I2C
