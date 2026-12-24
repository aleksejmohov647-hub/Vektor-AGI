theorem trace_bracket (A B : Mat14) : trace14 (bracket A B) = 0 := by
  let f : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then A ⟨i, hi⟩ ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  let g : Nat → Nat → Int := fun i k =>
    if hi : i < 14 then (if hk : k < 14 then B ⟨i, hi⟩ ⟨k, hk⟩ * A ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0
  have h1 : trace14 (bracket A B) =
      sum14Aux (fun i => sum14Aux (fun k => f i k) 14) 14 -
      sum14Aux (fun i => sum14Aux (fun k => g i k) 14) 14 := by
    unfold trace14 bracket matSub matMul sum14
    rw [← sum14Aux_sub]
    congr 1
    funext i
    by_cases hi : i < 14
    · simp only [hi, ↓reduceDIte]
      congr 1
      funext k
      by_cases hk : k < 14 <;> simp [f, g, hi, hk]
    · simp [hi, f, g, sum14Aux]
  have hswap : sum14Aux (fun i => sum14Aux (fun k => f i k) 14) 14 =
      sum14Aux (fun i => sum14Aux (fun k => g i k) 14) 14 := by
    rw [sum14Aux_comm]
    congr 1; funext k; congr 1; funext i
    by_cases hi : i < 14 <;> by_cases hk : k < 14 <;> simp [f, g, hi, hk, Int.mul_comm]
  rw [h1, hswap]
  omega
