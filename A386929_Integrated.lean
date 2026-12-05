import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

-- Integrated from the four individually verified source files.
-- The shared definitions are declared only once.
-- This integrated file requires a fresh Lean verification.
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace A386929

-- Interpret the base-b digits of N as decimal digits.
def T (b N : Nat) : Nat := Nat.ofDigits 10 (Nat.digits b N)

-- The least successful base, or zero if there is no successful base.
def a (N : Nat) : Nat :=
  if Nat.Prime (T 2 N) then 2
  else if Nat.Prime (T 3 N) then 3
  else if Nat.Prime (T 4 N) then 4
  else if Nat.Prime (T 5 N) then 5
  else if Nat.Prime (T 6 N) then 6
  else if Nat.Prime (T 7 N) then 7
  else if Nat.Prime (T 8 N) then 8
  else if Nat.Prime (T 9 N) then 9
  else if Nat.Prime (T 10 N) then 10
  else 0

-- Reinterpretation cannot decrease the value for bases at most ten.
theorem T_ge (b N : Nat) (hb : b <= 10) : N <= T b N := by
  unfold T
  calc
    N = Nat.ofDigits b (Nat.digits b N) := (Nat.ofDigits_digits b N).symm
    _ <= Nat.ofDigits 10 (Nat.digits b N) :=
      Nat.ofDigits_monotone _ hb

-- Congruences are preserved when the bases are congruent.
theorem T_congr (b N d : Nat) (h : Nat.ModEq d 10 b) :
    T b N % d = N % d := by
  have hc := Nat.ofDigits_modEq' 10 b d h (Nat.digits b N)
  rw [Nat.ofDigits_digits] at hc
  exact hc

-- The least significant digit is N modulo b.
theorem T_step (b N : Nat) (hb : 2 <= b) (hN : 0 < N) :
    T b N = N % b + 10 * T b (N / b) := by
  unfold T
  rw [Nat.digits_of_two_le_of_pos hb hN, Nat.ofDigits_cons]

-- A proper divisor greater than one excludes primality.
theorem nonprime_mod (x d : Nat) (hd : 1 < d) (hx : d < x)
    (hm : x % d = 0) : Not (Nat.Prime x) := by
  intro hp
  have hdiv : d ∣ x := Nat.dvd_of_mod_eq_zero hm
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

theorem nonprime_congr (b N d : Nat) (hc : Nat.ModEq d 10 b)
    (hm : N % d = 0) (hd : 1 < d) (hx : d < T b N) :
    Not (Nat.Prime (T b N)) := by
  exact nonprime_mod _ _ hd hx ((T_congr b N d hc).trans hm)

theorem nonprime_last_zero (b N : Nat) (hb : 2 <= b) (hN : 0 < N)
    (hm : N % b = 0) (hx : 2 < T b N) : Not (Nat.Prime (T b N)) := by
  have hs := T_step b N hb hN
  apply nonprime_mod (T b N) 2 (by decide) hx
  omega

-- No base between 2 and 10 produces a prime from a positive multiple of 90.
theorem no_prime_90n (n : Nat) (hn : 0 < n) (b : Nat)
    (hb : 2 <= b) (hb10 : b <= 10) : Not (Nat.Prime (T b (90 * n))) := by
  have hbig : 90 <= T b (90 * n) := by
    have h := T_ge b (90 * n) hb10
    omega
  interval_cases b
  · exact nonprime_congr 2 (90 * n) 2 (by decide) (by omega) (by decide) (by omega)
  · exact nonprime_last_zero 3 (90 * n) (by decide) (by omega) (by omega) (by omega)
  · exact nonprime_congr 4 (90 * n) 2 (by decide) (by omega) (by decide) (by omega)
  · exact nonprime_last_zero 5 (90 * n) (by decide) (by omega) (by omega) (by omega)
  · exact nonprime_congr 6 (90 * n) 2 (by decide) (by omega) (by decide) (by omega)
  · exact nonprime_congr 7 (90 * n) 3 (by decide) (by omega) (by decide) (by omega)
  · exact nonprime_congr 8 (90 * n) 2 (by decide) (by omega) (by decide) (by omega)
  · exact nonprime_last_zero 9 (90 * n) (by decide) (by omega) (by omega) (by omega)
  · exact nonprime_congr 10 (90 * n) 2 (by decide) (by omega) (by decide) (by omega)

-- Main theorem for OEIS A386929.
theorem a_90n (n : Nat) (hn : 0 < n) : a (90 * n) = 0 := by
  simp only [a,
    if_neg (no_prime_90n n hn 2 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 3 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 4 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 5 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 6 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 7 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 8 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 9 (by decide) (by decide)),
    if_neg (no_prime_90n n hn 10 (by decide) (by decide))]

end A386929

#check A386929.a_90n
#print axioms A386929.a_90n


namespace A386929

-- A successful base makes a(N) nonzero, whether or not it is the least base.
theorem a_ne_zero_of_prime (N b : Nat) (hb : 2 <= b) (hb10 : b <= 10)
    (hp : Nat.Prime (T b N)) : a N ≠ 0 := by
  interval_cases b <;> unfold a <;> split_ifs <;> simp_all

private theorem witness_from_value (k m b v : Nat) (hb : 2 <= b)
    (hb10 : b <= 10) (hv : T b (k * m) = v) (hp : Nat.Prime v) :
    a (k * m) ≠ 0 := by
  apply a_ne_zero_of_prime (k * m) b hb hb10
  rw [hv]
  exact hp

-- Each of the 89 smaller positive candidates has a certified counterexample.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem smaller_counterexample (k : Nat) (hk : 0 < k) (hk90 : k < 90) :
    ∃ m : Nat, 0 < m ∧ a (k * m) ≠ 0 := by
  interval_cases k
  · exact ⟨2, by decide, witness_from_value 1 2 3 2 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 2 1 3 2 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 3 1 2 11 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 4 1 3 11 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 5 1 2 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 6 1 5 11 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 7 1 4 13 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 8 1 5 13 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 9 1 6 13 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 10 1 3 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 11 1 4 23 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 12 1 9 13 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 13 1 4 31 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 14 2 5 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 15 1 6 23 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 16 1 5 31 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 17 1 4 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨22, by decide, witness_from_value 18 22 5 3041 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 19 1 4 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨11, by decide, witness_from_value 20 11 7 433 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 21 1 5 41 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 22 1 3 211 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 23 1 2 10111 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 24 2 9 53 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 25 1 6 41 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 26 1 5 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 27 1 6 43 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 28 1 5 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 29 1 4 131 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨148, by decide, witness_from_value 30 148 9 6073 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 31 1 7 43 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 32 2 9 71 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 33 1 5 113 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 34 1 3 1021 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 35 1 8 43 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨11, by decide, witness_from_value 36 11 5 3041 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 37 1 4 211 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 38 1 7 53 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 39 1 6 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨31, by decide, witness_from_value 40 31 9 1627 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 41 1 5 131 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 42 2 9 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 43 1 4 223 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 44 2 9 107 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 45 1 6 113 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 46 1 3 1201 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 47 1 2 101111 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 48 1 9 53 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 49 1 8 61 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 50 1 7 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨3, by decide, witness_from_value 51 3 5 1103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 52 1 7 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 53 1 4 311 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨27, by decide, witness_from_value 54 27 5 21313 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 55 1 4 313 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 56 1 5 211 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 57 1 8 71 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 58 1 3 2011 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 59 1 7 113 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨74, by decide, witness_from_value 60 74 9 6073 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 61 1 4 331 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, witness_from_value 62 4 7 503 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 63 1 5 223 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 64 1 9 71 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 65 1 8 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 66 1 9 73 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 67 1 3 2111 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 68 1 5 233 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 69 2 9 163 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨10, by decide, witness_from_value 70 10 9 857 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 71 1 4 1013 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨559, by decide, witness_from_value 72 559 5 2241443 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 73 1 4 1021 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, witness_from_value 74 4 5 2141 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 75 1 8 113 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨4, by decide, witness_from_value 76 4 7 613 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 77 1 4 1031 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨11, by decide, witness_from_value 78 11 9 1153 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 79 1 3 2221 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨68, by decide, witness_from_value 80 68 7 21601 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 81 1 5 311 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 82 1 9 101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 83 1 4 1103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 84 1 9 103 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 85 1 7 151 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨2, by decide, witness_from_value 86 2 3 20101 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 87 1 6 223 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 88 1 9 107 (by decide) (by decide) (by decide) (by norm_num)⟩
  · exact ⟨1, by decide, witness_from_value 89 1 2 1011001 (by decide) (by decide) (by decide) (by norm_num)⟩

-- 90 satisfies the property, and every positive integer satisfying it is at least 90.
theorem a_90_minimal :
    (∀ n : Nat, 0 < n → a (90 * n) = 0) ∧
    (∀ k : Nat, 0 < k → (∀ n : Nat, 0 < n → a (k * n) = 0) → 90 <= k) := by
  refine ⟨a_90n, ?_⟩
  intro k hk h
  by_contra hmin
  have hlt : k < 90 := by omega
  obtain ⟨m, hm, hne⟩ := smaller_counterexample k hk hlt
  exact hne (h m hm)

end A386929

#check A386929.a_90_minimal
#print axioms A386929.a_90_minimal

namespace A386929

-- A sufficient periodic condition, not a characterization of all zeros.
def residueCondition (N : Nat) : Prop :=
  N % 2 = 0 ∧
  (N % 5 = 0 ∨ N % 5 = 2 ∨ N % 5 = 4) ∧
  (N % 9 = 0 ∨ N % 9 = 2 ∨ N % 9 = 5 ∨ N % 9 = 6 ∨ N % 9 = 8 ∨
    (N % 9 = 4 ∧ N % 7 = 0)) ∧
  (N % 3 = 0 ∨ N % 7 = 0 ∨ N % 7 = 2 ∨ N % 7 = 4 ∨ N % 7 = 5 ∨ N % 7 = 6)

instance (N : Nat) : Decidable (residueCondition N) := by
  unfold residueCondition
  infer_instance

-- The periodic condition forces compositeness in each of the nine bases.
theorem no_prime_residue (N : Nat) (hN : 10 <= N) (h : residueCondition N)
    (b : Nat) (hb : 2 <= b) (hb10 : b <= 10) : Not (Nat.Prime (T b N)) := by
  unfold residueCondition at h
  rcases h with ⟨he, h5, h9, h7⟩
  have hbig : 10 <= T b N := le_trans hN (T_ge b N hb10)
  interval_cases b
  · exact nonprime_congr 2 N 2 (by decide) he (by decide) (by omega)
  · clear he h5 h7
    have hmod : (N % 9) % 3 = N % 3 := Nat.mod_mod_of_dvd N (by decide : 3 ∣ 9)
    by_cases hr : N % 3 = 1
    · have hm : N % 7 = 0 := by omega
      exact nonprime_congr 3 N 7 (by decide) hm (by decide) (by omega)
    · clear h9 hmod
      have hs := T_step 3 N (by decide) (by omega)
      exact nonprime_mod (T 3 N) 2 (by decide) (by omega) (by omega)
  · exact nonprime_congr 4 N 2 (by decide) he (by decide) (by omega)
  · clear he h9 h7
    have hs := T_step 5 N (by decide) (by omega)
    exact nonprime_mod (T 5 N) 2 (by decide) (by omega) (by omega)
  · exact nonprime_congr 6 N 2 (by decide) he (by decide) (by omega)
  · clear he h5 h9
    by_cases hr : N % 3 = 0
    · exact nonprime_congr 7 N 3 (by decide) hr (by decide) (by omega)
    · have hs := T_step 7 N (by decide) (by omega)
      by_cases hf : N % 7 = 5
      · exact nonprime_mod (T 7 N) 5 (by decide) (by omega) (by omega)
      · exact nonprime_mod (T 7 N) 2 (by decide) (by omega) (by omega)
  · exact nonprime_congr 8 N 2 (by decide) he (by decide) (by omega)
  · clear he h5 h7
    have hs := T_step 9 N (by decide) (by omega)
    by_cases hf : N % 9 = 5
    · exact nonprime_mod (T 9 N) 5 (by decide) (by omega) (by omega)
    · exact nonprime_mod (T 9 N) 2 (by decide) (by omega) (by omega)
  · exact nonprime_congr 10 N 2 (by decide) he (by decide) (by omega)

theorem a_residue_zero (N : Nat) (hN : 10 <= N) (h : residueCondition N) : a N = 0 := by
  have H (b : Nat) (hb : 2 <= b) (hb10 : b <= 10) := no_prime_residue N hN h b hb hb10
  simp only [a,
    if_neg (H 2 (by decide) (by decide)),
    if_neg (H 3 (by decide) (by decide)),
    if_neg (H 4 (by decide) (by decide)),
    if_neg (H 5 (by decide) (by decide)),
    if_neg (H 6 (by decide) (by decide)),
    if_neg (H 7 (by decide) (by decide)),
    if_neg (H 8 (by decide) (by decide)),
    if_neg (H 9 (by decide) (by decide)),
    if_neg (H 10 (by decide) (by decide))]

-- The condition depends only on the residue modulo 630.
theorem residue_mod (N : Nat) : residueCondition (N % 630) ↔ residueCondition N := by
  have h2 : (N % 630) % 2 = N % 2 := Nat.mod_mod_of_dvd N (by decide : 2 ∣ 630)
  have h3 : (N % 630) % 3 = N % 3 := Nat.mod_mod_of_dvd N (by decide : 3 ∣ 630)
  have h5 : (N % 630) % 5 = N % 5 := Nat.mod_mod_of_dvd N (by decide : 5 ∣ 630)
  have h7 : (N % 630) % 7 = N % 7 := Nat.mod_mod_of_dvd N (by decide : 7 ∣ 630)
  have h9 : (N % 630) % 9 = N % 9 := Nat.mod_mod_of_dvd N (by decide : 9 ∣ 630)
  simp only [residueCondition, h2, h3, h5, h7, h9]

theorem residue_period (N : Nat) : residueCondition (N + 630) ↔ residueCondition N := by
  have hm : (N + 630) % 630 = N % 630 := by omega
  calc
    residueCondition (N + 630) ↔ residueCondition ((N + 630) % 630) := (residue_mod (N + 630)).symm
    _ ↔ residueCondition (N % 630) := by rw [hm]
    _ ↔ residueCondition N := residue_mod N

end A386929

#check A386929.a_residue_zero
#print axioms A386929.a_residue_zero
#check A386929.residue_mod
#print axioms A386929.residue_mod
#check A386929.residue_period
#print axioms A386929.residue_period

namespace A386929

-- Count the classes by adding one residue at a time, with small checked steps.
private theorem countStep (n : Nat) :
    ((Finset.range (n+1)).filter residueCondition).card =
    ((Finset.range n).filter residueCondition).card + (if residueCondition n then 1 else 0) := by
  rw [Finset.range_add_one]
  by_cases h : residueCondition n
  · have hn : n ∉ (Finset.range n).filter residueCondition := by simp
    simp [Finset.filter_insert, h, hn]
  · simp [Finset.filter_insert, h]

private theorem count_0 : ((Finset.range 0).filter residueCondition).card = 0 := by simp

private theorem count_10 : ((Finset.range 10).filter residueCondition).card = 2 := by
  rw [countStep 9, countStep 8, countStep 7, countStep 6, countStep 5, countStep 4, countStep 3, countStep 2, countStep 1, countStep 0, count_0] <;> rfl

private theorem count_20 : ((Finset.range 20).filter residueCondition).card = 3 := by
  rw [countStep 19, countStep 18, countStep 17, countStep 16, countStep 15, countStep 14, countStep 13, countStep 12, countStep 11, countStep 10, count_10] <;> rfl

private theorem count_30 : ((Finset.range 30).filter residueCondition).card = 5 := by
  rw [countStep 29, countStep 28, countStep 27, countStep 26, countStep 25, countStep 24, countStep 23, countStep 22, countStep 21, countStep 20, count_20] <;> rfl

private theorem count_40 : ((Finset.range 40).filter residueCondition).card = 6 := by
  rw [countStep 39, countStep 38, countStep 37, countStep 36, countStep 35, countStep 34, countStep 33, countStep 32, countStep 31, countStep 30, count_30] <;> rfl

private theorem count_50 : ((Finset.range 50).filter residueCondition).card = 8 := by
  rw [countStep 49, countStep 48, countStep 47, countStep 46, countStep 45, countStep 44, countStep 43, countStep 42, countStep 41, countStep 40, count_40] <;> rfl

private theorem count_60 : ((Finset.range 60).filter residueCondition).card = 9 := by
  rw [countStep 59, countStep 58, countStep 57, countStep 56, countStep 55, countStep 54, countStep 53, countStep 52, countStep 51, countStep 50, count_50] <;> rfl

private theorem count_70 : ((Finset.range 70).filter residueCondition).card = 11 := by
  rw [countStep 69, countStep 68, countStep 67, countStep 66, countStep 65, countStep 64, countStep 63, countStep 62, countStep 61, countStep 60, count_60] <;> rfl

private theorem count_80 : ((Finset.range 80).filter residueCondition).card = 13 := by
  rw [countStep 79, countStep 78, countStep 77, countStep 76, countStep 75, countStep 74, countStep 73, countStep 72, countStep 71, countStep 70, count_70] <;> rfl

private theorem count_90 : ((Finset.range 90).filter residueCondition).card = 13 := by
  rw [countStep 89, countStep 88, countStep 87, countStep 86, countStep 85, countStep 84, countStep 83, countStep 82, countStep 81, countStep 80, count_80] <;> rfl

private theorem count_100 : ((Finset.range 100).filter residueCondition).card = 14 := by
  rw [countStep 99, countStep 98, countStep 97, countStep 96, countStep 95, countStep 94, countStep 93, countStep 92, countStep 91, countStep 90, count_90] <;> rfl

private theorem count_110 : ((Finset.range 110).filter residueCondition).card = 15 := by
  rw [countStep 109, countStep 108, countStep 107, countStep 106, countStep 105, countStep 104, countStep 103, countStep 102, countStep 101, countStep 100, count_100] <;> rfl

private theorem count_120 : ((Finset.range 120).filter residueCondition).card = 18 := by
  rw [countStep 119, countStep 118, countStep 117, countStep 116, countStep 115, countStep 114, countStep 113, countStep 112, countStep 111, countStep 110, count_110] <;> rfl

private theorem count_130 : ((Finset.range 130).filter residueCondition).card = 18 := by
  rw [countStep 129, countStep 128, countStep 127, countStep 126, countStep 125, countStep 124, countStep 123, countStep 122, countStep 121, countStep 120, count_120] <;> rfl

private theorem count_140 : ((Finset.range 140).filter residueCondition).card = 19 := by
  rw [countStep 139, countStep 138, countStep 137, countStep 136, countStep 135, countStep 134, countStep 133, countStep 132, countStep 131, countStep 130, count_130] <;> rfl

private theorem count_150 : ((Finset.range 150).filter residueCondition).card = 21 := by
  rw [countStep 149, countStep 148, countStep 147, countStep 146, countStep 145, countStep 144, countStep 143, countStep 142, countStep 141, countStep 140, count_140] <;> rfl

private theorem count_160 : ((Finset.range 160).filter residueCondition).card = 23 := by
  rw [countStep 159, countStep 158, countStep 157, countStep 156, countStep 155, countStep 154, countStep 153, countStep 152, countStep 151, countStep 150, count_150] <;> rfl

private theorem count_170 : ((Finset.range 170).filter residueCondition).card = 24 := by
  rw [countStep 169, countStep 168, countStep 167, countStep 166, countStep 165, countStep 164, countStep 163, countStep 162, countStep 161, countStep 160, count_160] <;> rfl

private theorem count_180 : ((Finset.range 180).filter residueCondition).card = 25 := by
  rw [countStep 179, countStep 178, countStep 177, countStep 176, countStep 175, countStep 174, countStep 173, countStep 172, countStep 171, countStep 170, count_170] <;> rfl

private theorem count_190 : ((Finset.range 190).filter residueCondition).card = 27 := by
  rw [countStep 189, countStep 188, countStep 187, countStep 186, countStep 185, countStep 184, countStep 183, countStep 182, countStep 181, countStep 180, count_180] <;> rfl

private theorem count_200 : ((Finset.range 200).filter residueCondition).card = 28 := by
  rw [countStep 199, countStep 198, countStep 197, countStep 196, countStep 195, countStep 194, countStep 193, countStep 192, countStep 191, countStep 190, count_190] <;> rfl

private theorem count_210 : ((Finset.range 210).filter residueCondition).card = 30 := by
  rw [countStep 209, countStep 208, countStep 207, countStep 206, countStep 205, countStep 204, countStep 203, countStep 202, countStep 201, countStep 200, count_200] <;> rfl

private theorem count_220 : ((Finset.range 220).filter residueCondition).card = 31 := by
  rw [countStep 219, countStep 218, countStep 217, countStep 216, countStep 215, countStep 214, countStep 213, countStep 212, countStep 211, countStep 210, count_210] <;> rfl

private theorem count_230 : ((Finset.range 230).filter residueCondition).card = 33 := by
  rw [countStep 229, countStep 228, countStep 227, countStep 226, countStep 225, countStep 224, countStep 223, countStep 222, countStep 221, countStep 220, count_220] <;> rfl

private theorem count_240 : ((Finset.range 240).filter residueCondition).card = 35 := by
  rw [countStep 239, countStep 238, countStep 237, countStep 236, countStep 235, countStep 234, countStep 233, countStep 232, countStep 231, countStep 230, count_230] <;> rfl

private theorem count_250 : ((Finset.range 250).filter residueCondition).card = 37 := by
  rw [countStep 249, countStep 248, countStep 247, countStep 246, countStep 245, countStep 244, countStep 243, countStep 242, countStep 241, countStep 240, count_240] <;> rfl

private theorem count_260 : ((Finset.range 260).filter residueCondition).card = 39 := by
  rw [countStep 259, countStep 258, countStep 257, countStep 256, countStep 255, countStep 254, countStep 253, countStep 252, countStep 251, countStep 250, count_250] <;> rfl

private theorem count_270 : ((Finset.range 270).filter residueCondition).card = 39 := by
  rw [countStep 269, countStep 268, countStep 267, countStep 266, countStep 265, countStep 264, countStep 263, countStep 262, countStep 261, countStep 260, count_260] <;> rfl

private theorem count_280 : ((Finset.range 280).filter residueCondition).card = 41 := by
  rw [countStep 279, countStep 278, countStep 277, countStep 276, countStep 275, countStep 274, countStep 273, countStep 272, countStep 271, countStep 270, count_270] <;> rfl

private theorem count_290 : ((Finset.range 290).filter residueCondition).card = 42 := by
  rw [countStep 289, countStep 288, countStep 287, countStep 286, countStep 285, countStep 284, countStep 283, countStep 282, countStep 281, countStep 280, count_280] <;> rfl

private theorem count_300 : ((Finset.range 300).filter residueCondition).card = 43 := by
  rw [countStep 299, countStep 298, countStep 297, countStep 296, countStep 295, countStep 294, countStep 293, countStep 292, countStep 291, countStep 290, count_290] <;> rfl

private theorem count_310 : ((Finset.range 310).filter residueCondition).card = 43 := by
  rw [countStep 309, countStep 308, countStep 307, countStep 306, countStep 305, countStep 304, countStep 303, countStep 302, countStep 301, countStep 300, count_300] <;> rfl

private theorem count_320 : ((Finset.range 320).filter residueCondition).card = 45 := by
  rw [countStep 319, countStep 318, countStep 317, countStep 316, countStep 315, countStep 314, countStep 313, countStep 312, countStep 311, countStep 310, count_310] <;> rfl

private theorem count_330 : ((Finset.range 330).filter residueCondition).card = 47 := by
  rw [countStep 329, countStep 328, countStep 327, countStep 326, countStep 325, countStep 324, countStep 323, countStep 322, countStep 321, countStep 320, count_320] <;> rfl

private theorem count_340 : ((Finset.range 340).filter residueCondition).card = 48 := by
  rw [countStep 339, countStep 338, countStep 337, countStep 336, countStep 335, countStep 334, countStep 333, countStep 332, countStep 331, countStep 330, count_330] <;> rfl

private theorem count_350 : ((Finset.range 350).filter residueCondition).card = 49 := by
  rw [countStep 349, countStep 348, countStep 347, countStep 346, countStep 345, countStep 344, countStep 343, countStep 342, countStep 341, countStep 340, count_340] <;> rfl

private theorem count_360 : ((Finset.range 360).filter residueCondition).card = 50 := by
  rw [countStep 359, countStep 358, countStep 357, countStep 356, countStep 355, countStep 354, countStep 353, countStep 352, countStep 351, countStep 350, count_350] <;> rfl

private theorem count_370 : ((Finset.range 370).filter residueCondition).card = 53 := by
  rw [countStep 369, countStep 368, countStep 367, countStep 366, countStep 365, countStep 364, countStep 363, countStep 362, countStep 361, countStep 360, count_360] <;> rfl

private theorem count_380 : ((Finset.range 380).filter residueCondition).card = 53 := by
  rw [countStep 379, countStep 378, countStep 377, countStep 376, countStep 375, countStep 374, countStep 373, countStep 372, countStep 371, countStep 370, count_370] <;> rfl

private theorem count_390 : ((Finset.range 390).filter residueCondition).card = 55 := by
  rw [countStep 389, countStep 388, countStep 387, countStep 386, countStep 385, countStep 384, countStep 383, countStep 382, countStep 381, countStep 380, count_380] <;> rfl

private theorem count_400 : ((Finset.range 400).filter residueCondition).card = 56 := by
  rw [countStep 399, countStep 398, countStep 397, countStep 396, countStep 395, countStep 394, countStep 393, countStep 392, countStep 391, countStep 390, count_390] <;> rfl

private theorem count_410 : ((Finset.range 410).filter residueCondition).card = 58 := by
  rw [countStep 409, countStep 408, countStep 407, countStep 406, countStep 405, countStep 404, countStep 403, countStep 402, countStep 401, countStep 400, count_400] <;> rfl

private theorem count_420 : ((Finset.range 420).filter residueCondition).card = 60 := by
  rw [countStep 419, countStep 418, countStep 417, countStep 416, countStep 415, countStep 414, countStep 413, countStep 412, countStep 411, countStep 410, count_410] <;> rfl

private theorem count_430 : ((Finset.range 430).filter residueCondition).card = 62 := by
  rw [countStep 429, countStep 428, countStep 427, countStep 426, countStep 425, countStep 424, countStep 423, countStep 422, countStep 421, countStep 420, count_420] <;> rfl

private theorem count_440 : ((Finset.range 440).filter residueCondition).card = 64 := by
  rw [countStep 439, countStep 438, countStep 437, countStep 436, countStep 435, countStep 434, countStep 433, countStep 432, countStep 431, countStep 430, count_430] <;> rfl

private theorem count_450 : ((Finset.range 450).filter residueCondition).card = 65 := by
  rw [countStep 449, countStep 448, countStep 447, countStep 446, countStep 445, countStep 444, countStep 443, countStep 442, countStep 441, countStep 440, count_440] <;> rfl

private theorem count_460 : ((Finset.range 460).filter residueCondition).card = 67 := by
  rw [countStep 459, countStep 458, countStep 457, countStep 456, countStep 455, countStep 454, countStep 453, countStep 452, countStep 451, countStep 450, count_450] <;> rfl

private theorem count_470 : ((Finset.range 470).filter residueCondition).card = 68 := by
  rw [countStep 469, countStep 468, countStep 467, countStep 466, countStep 465, countStep 464, countStep 463, countStep 462, countStep 461, countStep 460, count_460] <;> rfl

private theorem count_480 : ((Finset.range 480).filter residueCondition).card = 69 := by
  rw [countStep 479, countStep 478, countStep 477, countStep 476, countStep 475, countStep 474, countStep 473, countStep 472, countStep 471, countStep 470, count_470] <;> rfl

private theorem count_490 : ((Finset.range 490).filter residueCondition).card = 70 := by
  rw [countStep 489, countStep 488, countStep 487, countStep 486, countStep 485, countStep 484, countStep 483, countStep 482, countStep 481, countStep 480, count_480] <;> rfl

private theorem count_500 : ((Finset.range 500).filter residueCondition).card = 73 := by
  rw [countStep 499, countStep 498, countStep 497, countStep 496, countStep 495, countStep 494, countStep 493, countStep 492, countStep 491, countStep 490, count_490] <;> rfl

private theorem count_510 : ((Finset.range 510).filter residueCondition).card = 74 := by
  rw [countStep 509, countStep 508, countStep 507, countStep 506, countStep 505, countStep 504, countStep 503, countStep 502, countStep 501, countStep 500, count_500] <;> rfl

private theorem count_520 : ((Finset.range 520).filter residueCondition).card = 75 := by
  rw [countStep 519, countStep 518, countStep 517, countStep 516, countStep 515, countStep 514, countStep 513, countStep 512, countStep 511, countStep 510, count_510] <;> rfl

private theorem count_530 : ((Finset.range 530).filter residueCondition).card = 77 := by
  rw [countStep 529, countStep 528, countStep 527, countStep 526, countStep 525, countStep 524, countStep 523, countStep 522, countStep 521, countStep 520, count_520] <;> rfl

private theorem count_540 : ((Finset.range 540).filter residueCondition).card = 78 := by
  rw [countStep 539, countStep 538, countStep 537, countStep 536, countStep 535, countStep 534, countStep 533, countStep 532, countStep 531, countStep 530, count_530] <;> rfl

private theorem count_550 : ((Finset.range 550).filter residueCondition).card = 79 := by
  rw [countStep 549, countStep 548, countStep 547, countStep 546, countStep 545, countStep 544, countStep 543, countStep 542, countStep 541, countStep 540, count_540] <;> rfl

private theorem count_560 : ((Finset.range 560).filter residueCondition).card = 79 := by
  rw [countStep 559, countStep 558, countStep 557, countStep 556, countStep 555, countStep 554, countStep 553, countStep 552, countStep 551, countStep 550, count_550] <;> rfl

private theorem count_570 : ((Finset.range 570).filter residueCondition).card = 81 := by
  rw [countStep 569, countStep 568, countStep 567, countStep 566, countStep 565, countStep 564, countStep 563, countStep 562, countStep 561, countStep 560, count_560] <;> rfl

private theorem count_580 : ((Finset.range 580).filter residueCondition).card = 82 := by
  rw [countStep 579, countStep 578, countStep 577, countStep 576, countStep 575, countStep 574, countStep 573, countStep 572, countStep 571, countStep 570, count_570] <;> rfl

private theorem count_590 : ((Finset.range 590).filter residueCondition).card = 83 := by
  rw [countStep 589, countStep 588, countStep 587, countStep 586, countStep 585, countStep 584, countStep 583, countStep 582, countStep 581, countStep 580, count_580] <;> rfl

private theorem count_600 : ((Finset.range 600).filter residueCondition).card = 85 := by
  rw [countStep 599, countStep 598, countStep 597, countStep 596, countStep 595, countStep 594, countStep 593, countStep 592, countStep 591, countStep 590, count_590] <;> rfl

private theorem count_610 : ((Finset.range 610).filter residueCondition).card = 87 := by
  rw [countStep 609, countStep 608, countStep 607, countStep 606, countStep 605, countStep 604, countStep 603, countStep 602, countStep 601, countStep 600, count_600] <;> rfl

private theorem count_620 : ((Finset.range 620).filter residueCondition).card = 89 := by
  rw [countStep 619, countStep 618, countStep 617, countStep 616, countStep 615, countStep 614, countStep 613, countStep 612, countStep 611, countStep 610, count_610] <;> rfl

private theorem count_630 : ((Finset.range 630).filter residueCondition).card = 90 := by
  rw [countStep 629, countStep 628, countStep 627, countStep 626, countStep 625, countStep 624, countStep 623, countStep 622, countStep 621, countStep 620, count_620] <;> rfl

theorem residue_count : ((Finset.range 630).filter residueCondition).card = 90 := count_630

end A386929

#check A386929.residue_count
#print axioms A386929.residue_count

namespace A386929

-- A positive shift below 630 must move at least one of these three members out of the set.
private theorem shift_1 (k : Nat) (hl : 1 <= k) (hu : k < 31) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_31 (k : Nat) (hl : 31 <= k) (hu : k < 61) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_61 (k : Nat) (hl : 61 <= k) (hu : k < 91) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_91 (k : Nat) (hl : 91 <= k) (hu : k < 121) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_121 (k : Nat) (hl : 121 <= k) (hu : k < 151) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_151 (k : Nat) (hl : 151 <= k) (hu : k < 181) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_181 (k : Nat) (hl : 181 <= k) (hu : k < 211) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_211 (k : Nat) (hl : 211 <= k) (hu : k < 241) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_241 (k : Nat) (hl : 241 <= k) (hu : k < 271) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_271 (k : Nat) (hl : 271 <= k) (hu : k < 301) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_301 (k : Nat) (hl : 301 <= k) (hu : k < 331) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_331 (k : Nat) (hl : 331 <= k) (hu : k < 361) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_361 (k : Nat) (hl : 361 <= k) (hu : k < 391) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_391 (k : Nat) (hl : 391 <= k) (hu : k < 421) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_421 (k : Nat) (hl : 421 <= k) (hu : k < 451) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_451 (k : Nat) (hl : 451 <= k) (hu : k < 481) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_481 (k : Nat) (hl : 481 <= k) (hu : k < 511) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_511 (k : Nat) (hl : 511 <= k) (hu : k < 541) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_541 (k : Nat) (hl : 541 <= k) (hu : k < 571) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_571 (k : Nat) (hl : 571 <= k) (hu : k < 601) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

private theorem shift_601 (k : Nat) (hl : 601 <= k) (hu : k < 630) :
    ¬ (residueCondition k ∧ residueCondition (314 + k) ∧ residueCondition (112 + k)) := by
  interval_cases k <;> decide

theorem no_small_shift_certificate :
    ∀ k : Fin 630, 0 < k.val →
      ¬ (residueCondition k.val ∧ residueCondition (314 + k.val) ∧
        residueCondition (112 + k.val)) := by
  intro k hk
  have hlt : k.val < 630 := k.isLt
  by_cases h31 : k.val < 31
  · exact shift_1 k.val (by omega) h31
  by_cases h61 : k.val < 61
  · exact shift_31 k.val (by omega) h61
  by_cases h91 : k.val < 91
  · exact shift_61 k.val (by omega) h91
  by_cases h121 : k.val < 121
  · exact shift_91 k.val (by omega) h121
  by_cases h151 : k.val < 151
  · exact shift_121 k.val (by omega) h151
  by_cases h181 : k.val < 181
  · exact shift_151 k.val (by omega) h181
  by_cases h211 : k.val < 211
  · exact shift_181 k.val (by omega) h211
  by_cases h241 : k.val < 241
  · exact shift_211 k.val (by omega) h241
  by_cases h271 : k.val < 271
  · exact shift_241 k.val (by omega) h271
  by_cases h301 : k.val < 301
  · exact shift_271 k.val (by omega) h301
  by_cases h331 : k.val < 331
  · exact shift_301 k.val (by omega) h331
  by_cases h361 : k.val < 361
  · exact shift_331 k.val (by omega) h361
  by_cases h391 : k.val < 391
  · exact shift_361 k.val (by omega) h391
  by_cases h421 : k.val < 421
  · exact shift_391 k.val (by omega) h421
  by_cases h451 : k.val < 451
  · exact shift_421 k.val (by omega) h451
  by_cases h481 : k.val < 481
  · exact shift_451 k.val (by omega) h481
  by_cases h511 : k.val < 511
  · exact shift_481 k.val (by omega) h511
  by_cases h541 : k.val < 541
  · exact shift_511 k.val (by omega) h541
  by_cases h571 : k.val < 571
  · exact shift_541 k.val (by omega) h571
  by_cases h601 : k.val < 601
  · exact shift_571 k.val (by omega) h601
  exact shift_601 k.val (by omega) hlt

theorem residue_period_minimal (k : Nat) (hk : 0 < k)
    (h : ∀ N : Nat, residueCondition (N + k) ↔ residueCondition N) : 630 <= k := by
  by_contra hmin
  have hlt : k < 630 := by omega
  have h0 : residueCondition 0 := by decide
  have h314 : residueCondition 314 := by decide
  have h112 : residueCondition 112 := by decide
  have hk0 : residueCondition k := by
    simpa using (h 0).mpr h0
  have hk314 : residueCondition (314 + k) := (h 314).mpr h314
  have hk112 : residueCondition (112 + k) := (h 112).mpr h112
  exact no_small_shift_certificate ⟨k, hlt⟩ hk ⟨hk0, hk314, hk112⟩

end A386929

#check A386929.no_small_shift_certificate
#print axioms A386929.no_small_shift_certificate
#check A386929.residue_period_minimal
#print axioms A386929.residue_period_minimal
