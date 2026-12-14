/- Standalone Lean core. Counterexamples are restricted to positive starting values
   when taking a minimum: zero is a fixed point and must not be the minimum. -/
namespace CollatzEmriye.Minimal

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

def reaches (n k : Nat) : Prop := iter k n = 1

def IsCounterexample (n : Nat) : Prop := ∀ k, iter k n ≠ 1

def IsMinimal (n : Nat) : Prop :=
  0 < n ∧ IsCounterexample n ∧ ∀ m, 0 < m → m < n → ¬ IsCounterexample m

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simpa [Nat.succ_add, iter] using ih (step n)

theorem counterexample_iter {n : Nat} (h : IsCounterexample n) (j : Nat) :
    IsCounterexample (iter j n) := by
  intro k hk
  exact h (j + k) (by rw [iter_add]; exact hk)

theorem counterexample_step {n : Nat} (h : IsCounterexample n) :
    IsCounterexample (step n) := counterexample_iter h 1

theorem even_descent {n : Nat} (hn : 1 < n) (he : n % 2 = 0)
    (h : IsCounterexample n) :
    0 < n / 2 ∧ n / 2 < n ∧ IsCounterexample (n / 2) := by
  have hc := counterexample_step h
  simp only [step, he, ite_true] at hc
  exact ⟨by omega, by omega, hc⟩

theorem mod4_iter (n : Nat) (hr : n % 4 = 1) :
    iter 3 n = (3 * n + 1) / 4 := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : (3 * n + 1) % 2 = 0 := by omega
  have h2 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  simp [iter, step, h0, h1, h2] <;> omega

theorem mod4_descent {n : Nat} (hn : 1 < n) (hr : n % 4 = 1)
    (h : IsCounterexample n) :
    0 < (3 * n + 1) / 4 ∧ (3 * n + 1) / 4 < n ∧
      IsCounterexample ((3 * n + 1) / 4) := by
  have hc := counterexample_iter h 3
  rw [mod4_iter n hr] at hc
  exact ⟨by omega, by omega, hc⟩

theorem minimal_gt_one {n : Nat} (h : IsMinimal n) : 1 < n := by
  have hn := h.1
  have hne := h.2.1 0
  simp only [iter] at hne
  omega

theorem minimal_odd {n : Nat} (h : IsMinimal n) : n % 2 = 1 := by
  by_cases he : n % 2 = 0
  · obtain ⟨hp, hl, hc⟩ := even_descent (minimal_gt_one h) he h.2.1
    exact False.elim (h.2.2 _ hp hl hc)
  · omega

theorem minimal_mod4 {n : Nat} (h : IsMinimal n) : n % 4 = 3 := by
  have ho := minimal_odd h
  by_cases hr : n % 4 = 1
  · obtain ⟨hp, hl, hc⟩ := mod4_descent (minimal_gt_one h) hr h.2.1
    exact False.elim (h.2.2 _ hp hl hc)
  · omega

-- The shortcut map T performs one division by two per step (not the odd-only map).
def shortcut (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem counterexample_shortcut {n : Nat} (h : IsCounterexample n) :
    IsCounterexample (shortcut n) := by
  by_cases he : n % 2 = 0
  · simpa [shortcut, step, he] using counterexample_step h
  · have ho : n % 2 = 1 := by omega
    have hn : (3 * n + 1) % 2 = 0 := by omega
    have hc := counterexample_iter h 2
    simpa [iter, step, shortcut, he, hn] using hc

def shortIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => shortIter k (shortcut n)

theorem counterexample_shortIter {n : Nat} (h : IsCounterexample n) (j : Nat) :
    IsCounterexample (shortIter j n) := by
  induction j generalizing n with
  | zero => exact h
  | succ j ih => exact ih (counterexample_shortcut h)

-- Unbounded symbolic cylinder proofs, not tests of their least representatives.
theorem mod16_3_descent (n : Nat) (hr : n % 16 = 3) :
    0 < shortIter 4 n ∧ shortIter 4 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
  have h3 : (((3*((3*n+1)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, ite_false, ite_true]
  omega

theorem minimal_mod16 {n : Nat} (h : IsMinimal n) :
    n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15 := by
  have h4 := minimal_mod4 h
  by_cases hr : n % 16 = 3
  · obtain ⟨hp, hl⟩ := mod16_3_descent n hr
    exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 4))
  · omega

theorem mod32_descent (n : Nat) (hr : n % 32 = 11 ∨ n % 32 = 23) :
    0 < shortIter 5 n ∧ shortIter 5 n < n := by
  rcases hr with hr | hr
  · have h0 : n % 2 ≠ 0 := by omega
    have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
    have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
    have h3 : (((3*((3*n+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
    have h4 : ((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
    simp only [shortIter, shortcut, h0, h1, h2, h3, h4, ite_false, ite_true]
    omega
  · have h0 : n % 2 ≠ 0 := by omega
    have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
    have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
    have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
    have h4 : (((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
    simp only [shortIter, shortcut, h0, h1, h2, h3, h4, ite_false, ite_true]
    omega

theorem minimal_mod32 {n : Nat} (h : IsMinimal n) :
    n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  have h16 := minimal_mod16 h
  by_cases hr : n % 32 = 11 ∨ n % 32 = 23
  · obtain ⟨hp, hl⟩ := mod32_descent n hr
    exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 5))
  · omega

-- mod-128 sieve: lifts of the mod-32 survivors {7,15,27,31} that die are
-- {7,15,59}; survivors mod 128: {27,31,39,47,63,71,79,91,95,103,111,123,127}.
theorem mod128_7_descent (n : Nat) (hr : n % 128 = 7) :
    0 < shortIter 7 n ∧ shortIter 7 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h4 : (((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
  have h6 : (((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, ite_false, ite_true]
  omega

theorem mod128_15_descent (n : Nat) (hr : n % 128 = 15) :
    0 < shortIter 7 n ∧ shortIter 7 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h5 : (((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  have h6 : ((((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, ite_false, ite_true]
  omega

theorem mod128_59_descent (n : Nat) (hr : n % 128 = 59) :
    0 < shortIter 7 n ∧ shortIter 7 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
  have h3 : (((3*((3*n+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h6 : (((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, ite_false, ite_true]
  omega

theorem minimal_mod128 {n : Nat} (h : IsMinimal n) :
    n % 128 = 27 ∨ n % 128 = 31 ∨ n % 128 = 39 ∨ n % 128 = 47 ∨
    n % 128 = 63 ∨ n % 128 = 71 ∨ n % 128 = 79 ∨ n % 128 = 91 ∨
    n % 128 = 95 ∨ n % 128 = 103 ∨ n % 128 = 111 ∨ n % 128 = 123 ∨
    n % 128 = 127 := by
  have h32 := minimal_mod32 h
  by_cases hr : n % 128 = 7 ∨ n % 128 = 15 ∨ n % 128 = 59
  · rcases hr with hr | hr | hr
    · obtain ⟨hp, hl⟩ := mod128_7_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 7))
    · obtain ⟨hp, hl⟩ := mod128_15_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 7))
    · obtain ⟨hp, hl⟩ := mod128_59_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 7))
  · omega

-- mod-256 sieve: lifts of the mod-128 survivors
-- {27,31,39,47,63,71,79,91,95,103,111,123,127} that die are
-- {39,79,95,123,175,199,219}; survivors mod 256:
-- {27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255}.
theorem mod256_39_descent (n : Nat) (hr : n % 256 = 39) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h4 : (((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2) % 2 ≠ 0 := by omega
  have h6 : ((3*((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h7 : (((3*((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_79_descent (n : Nat) (hr : n % 256 = 79) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h5 : (((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  have h6 : ((((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2)/2) % 2 ≠ 0 := by omega
  have h7 : ((3*((((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2)/2)+1)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_95_descent (n : Nat) (hr : n % 256 = 95) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h6 : (((3*((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  have h7 : ((((3*((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)+1)/2)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_123_descent (n : Nat) (hr : n % 256 = 123) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
  have h3 : (((3*((3*n+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h6 : (((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h7 : ((3*(((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_175_descent (n : Nat) (hr : n % 256 = 175) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h5 : (((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h6 : ((3*(((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
  have h7 : (((3*(((3*((3*((3*((3*n+1)/2)+1)/2)+1)/2)+1)/2)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_199_descent (n : Nat) (hr : n % 256 = 199) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h3 : ((3*((3*((3*n+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h4 : (((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
  have h6 : (((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h7 : ((3*(((3*(((3*((3*((3*n+1)/2)+1)/2)+1)/2)/2)+1)/2)/2)+1)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem mod256_219_descent (n : Nat) (hr : n % 256 = 219) :
    0 < shortIter 8 n ∧ shortIter 8 n < n := by
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
  have h3 : (((3*((3*n+1)/2)+1)/2)/2) % 2 ≠ 0 := by omega
  have h4 : ((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2) % 2 ≠ 0 := by omega
  have h5 : ((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2) % 2 ≠ 0 := by omega
  have h6 : ((3*((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2)+1)/2) % 2 = 0 := by omega
  have h7 : (((3*((3*((3*(((3*((3*n+1)/2)+1)/2)/2)+1)/2)+1)/2)+1)/2)/2) % 2 = 0 := by omega
  simp only [shortIter, shortcut, h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
  omega

theorem minimal_mod256 {n : Nat} (h : IsMinimal n) :
    n % 256 = 27 ∨ n % 256 = 31 ∨ n % 256 = 47 ∨ n % 256 = 63 ∨
    n % 256 = 71 ∨ n % 256 = 91 ∨ n % 256 = 103 ∨ n % 256 = 111 ∨
    n % 256 = 127 ∨ n % 256 = 155 ∨ n % 256 = 159 ∨ n % 256 = 167 ∨
    n % 256 = 191 ∨ n % 256 = 207 ∨ n % 256 = 223 ∨ n % 256 = 231 ∨
    n % 256 = 239 ∨ n % 256 = 251 ∨ n % 256 = 255 := by
  have h128 := minimal_mod128 h
  by_cases hr : n % 256 = 39 ∨ n % 256 = 79 ∨ n % 256 = 95 ∨
      n % 256 = 123 ∨ n % 256 = 175 ∨ n % 256 = 199 ∨ n % 256 = 219
  · rcases hr with hr | hr | hr | hr | hr | hr | hr
    · obtain ⟨hp, hl⟩ := mod256_39_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_79_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_95_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_123_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_175_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_199_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
    · obtain ⟨hp, hl⟩ := mod256_219_descent n hr
      exact False.elim (h.2.2 _ hp hl (counterexample_shortIter h.2.1 8))
  · omega

-- mod-512 sieve: both lifts of every mod-256 survivor survive 9 shortcut
-- steps. Every lift's 9-step parity word is forced, but only the lifts of 63
-- have fewer than 6 odd steps (3^o < 512 is necessary for descent), and for
-- 63 the 9-step orbit is 63→95→143→215→323→485→728→364→182→91 ≥ 63, so no
-- class dies. Survivors mod 512 are all 38 lifts.
theorem minimal_mod512 {n : Nat} (h : IsMinimal n) :
    n % 512 = 27 ∨ n % 512 = 31 ∨ n % 512 = 47 ∨ n % 512 = 63 ∨
    n % 512 = 71 ∨ n % 512 = 91 ∨ n % 512 = 103 ∨ n % 512 = 111 ∨
    n % 512 = 127 ∨ n % 512 = 155 ∨ n % 512 = 159 ∨ n % 512 = 167 ∨
    n % 512 = 191 ∨ n % 512 = 207 ∨ n % 512 = 223 ∨ n % 512 = 231 ∨
    n % 512 = 239 ∨ n % 512 = 251 ∨ n % 512 = 255 ∨ n % 512 = 283 ∨
    n % 512 = 287 ∨ n % 512 = 303 ∨ n % 512 = 319 ∨ n % 512 = 327 ∨
    n % 512 = 347 ∨ n % 512 = 359 ∨ n % 512 = 367 ∨ n % 512 = 383 ∨
    n % 512 = 411 ∨ n % 512 = 415 ∨ n % 512 = 423 ∨ n % 512 = 447 ∨
    n % 512 = 463 ∨ n % 512 = 479 ∨ n % 512 = 487 ∨ n % 512 = 495 ∨
    n % 512 = 507 ∨ n % 512 = 511 := by
  have h256 := minimal_mod256 h
  omega

private theorem eight_le_pow (v : Nat) (hv : 3 ≤ v) : 8 ≤ 2 ^ v := by
  obtain ⟨t, rfl⟩ : ∃ t, v = t + 3 := ⟨v - 3, by omega⟩
  have ht : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have he : 2 ^ (t + 3) = 2 ^ t * 8 := by rw [Nat.pow_add]
  rw [he]
  omega

-- An odd-only one-cycle is encoded without truncated division:
-- 2^v*x = 3*x+1, with x positive. No maximal-valuation assumption is needed.
theorem odd_one_cycle (x v : Nat) (hx : 0 < x)
    (h : 2 ^ v * x = 3 * x + 1) : x = 1 ∧ v = 2 := by
  have hp : 2 ^ v ≤ 4 := by
    by_cases hh : 2 ^ v ≤ 4
    · exact hh
    · have hm : 5 * x ≤ 2 ^ v * x := Nat.mul_le_mul_right x (by omega)
      omega
  have hv : v ≤ 2 := by
    by_cases hh : v ≤ 2
    · exact hh
    · have hm := eight_le_pow v (by omega)
      omega
  have hc : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp at h ⊢ <;> omega

-- Two odd-map steps cannot form a nontrivial cycle either.
-- The exact equations and positive exponents are essential (not floor equations).
theorem odd_two_cycle_ordered (x y a b : Nat) (hx : 0 < x) (hxy : x ≤ y)
    (ha : 0 < a) (hb : 0 < b)
    (h1 : 2 ^ a * y = 3 * x + 1) (h2 : 2 ^ b * x = 3 * y + 1) :
    x = 1 ∧ y = 1 := by
  have hpa : 2 ^ a ≤ 4 := by
    by_cases hh : 2 ^ a ≤ 4
    · exact hh
    · have hm := Nat.mul_le_mul_right y (show 5 ≤ 2 ^ a by omega)
      omega
  have hau : a ≤ 2 := by
    by_cases hh : a ≤ 2
    · exact hh
    · have hm := eight_le_pow a (by omega)
      omega
  have hac : a = 1 ∨ a = 2 := by omega
  rcases hac with rfl | rfl
  · simp at h1
    have hbu : b ≤ 2 := by
      by_cases hh : b ≤ 2
      · exact hh
      · have hm := eight_le_pow b (by omega)
        have hn := Nat.mul_le_mul_right x hm
        omega
    have hbc : b = 1 ∨ b = 2 := by omega
    rcases hbc with rfl | rfl <;> simp at h2 <;> omega
  · simp at h1
    omega

theorem odd_two_cycle (x y a b : Nat) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b)
    (h1 : 2 ^ a * y = 3 * x + 1) (h2 : 2 ^ b * x = 3 * y + 1) :
    x = 1 ∧ y = 1 := by
  by_cases hxy : x ≤ y
  · exact odd_two_cycle_ordered x y a b hx hxy ha hb h1 h2
  · obtain ⟨hy1, hx1⟩ := odd_two_cycle_ordered y x b a hy (by omega) hb ha h2 h1
    exact ⟨hx1, hy1⟩

end CollatzEmriye.Minimal
