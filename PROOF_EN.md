# A386929 — Proof Verification Materials

Author (Human Contributor): TETSUYA UEDA

Revision Date: December 3, 2026; contributor review confirmed: December 5, 2026.

License: CC BY 4.0 ([Official License](https://creativecommons.org/licenses/by/4.0/))

Explanatory materials for a proof using AI assistance from ChatGPT and Claude. The corresponding formal proof is A386929\_Integrated.lean. The formal proof has been successfully re-executed in the public folder. The human contributor has reviewed the proof materials and approved publication on December 5, 2026. Unproven conjectures are not addressed.

## 1. Definitions and Basic Lemmas

Let d\_i be each digit of the b-ary representation of a positive integer N, where 2 ≤ b ≤ 10.

- N = Σ d\_i b^i

- T\_b(N) = Σ d\_i 10^i

- a(N) is the smallest base b for which T\_b(N) is a prime number; otherwise, it is 0.

Since the digits d\_i are non-negative, T\_b(N) ≥ N. Furthermore, if 10 ≡ b (mod d), then each power is congruent, so T\_b(N) ≡ N (mod d). Since the last digit is N mod b, we have T\_b(N) ≡ (N mod b) (mod 10) (the N mod b on the right-hand side is the remainder itself). This allows us to show that the transformed number is divisible by 2, 3, 5, 7, etc., without having to calculate it directly. To prove compositeness using a divisor, the divisor must be greater than 1 and less than the number being tested.

## 2. Multiples of 90

Let N = 90*n, where n ≥ 1. For every base, T\_b(N) ≥ 90.

| Base b | Reason it is composite |
|---|---|
| 2, 4, 6, 8, 10 | 10 and b are congruent modulo 2. Since N is even, T is also even. |
| 3, 5, 9 | Since N is divisible by b, T ends in 0. |
| 7 | 10 and 7 are congruent modulo 3. Since N is divisible by 3, T is also divisible by 3. |

Since each has a proper divisor, none is prime. Since the test fails for all 9 bases, a(90n) = 0.

Lean: `a_90n`.

## 3. Minimality of 90

For each k such that 1 ≤ k ≤ 89, we need only choose a positive integer m and a base b such that T\_b(km) is a prime number. It is not necessary to find the smallest base that satisfies this condition. This is because if there is even one base that satisfies the condition, then a(km) ≠ 0. The following table contains all 89 entries extracted from the `smaller_counterexample` in the integrated version of Lean; the transformations and primality have been verified in Lean.

| k | m | b | T\_b(km) |
|---:|---:|---:|---:|
| 1 | 2 | 3 | 2 |
| 2 | 1 | 3 | 2 |
| 3 | 1 | 2 | 11 |
| 4 | 1 | 3 | 11 |
| 5 | 1 | 2 | 101 |
| 6 | 1 | 5 | 11 |
| 7 | 1 | 4 | 13 |
| 8 | 1 | 5 | 13 |
| 9 | 1 | 6 | 13 |
| 10 | 1 | 3 | 101 |
| 11 | 1 | 4 | 23 |
| 12 | 1 | 9 | 13 |
| 13 | 1 | 4 | 31 |
| 14 | 2 | 5 | 103 |
| 15 | 1 | 6 | 23 |
| 16 | 1 | 5 | 31 |
| 17 | 1 | 4 | 101 |
| 18 | 22 | 5 | 3041 |
| 19 | 1 | 4 | 103 |
| 20 | 11 | 7 | 433 |
| 21 | 1 | 5 | 41 |
| 22 | 1 | 3 | 211 |
| 23 | 1 | 2 | 10111 |
| 24 | 2 | 9 | 53 |
| 25 | 1 | 6 | 41 |
| 26 | 1 | 5 | 101 |
| 27 | 1 | 6 | 43 |
| 28 | 1 | 5 | 103 |
| 29 | 1 | 4 | 131 |
| 30 | 148 | 9 | 6073 |
| 31 | 1 | 7 | 43 |
| 32 | 2 | 9 | 71 |
| 33 | 1 | 5 | 113 |
| 34 | 1 | 3 | 1021 |
| 35 | 1 | 8 | 43 |
| 36 | 11 | 5 | 3041 |
| 37 | 1 | 4 | 211 |
| 38 | 1 | 7 | 53 |
| 39 | 1 | 6 | 103 |
| 40 | 31 | 9 | 1627 |
| 41 | 1 | 5 | 131 |
| 42 | 2 | 9 | 103 |
| 43 | 1 | 4 | 223 |
| 44 | 2 | 9 | 107 |
| 45 | 1 | 6 | 113 |
| 46 | 1 | 3 | 1201 |
| 47 | 1 | 2 | 101111 |
| 48 | 1 | 9 | 53 |
| 49 | 1 | 8 | 61 |
| 50 | 1 | 7 | 101 |
| 51 | 3 | 5 | 1103 |
| 52 | 1 | 7 | 103 |
| 53 | 1 | 4 | 311 |
| 54 | 27 | 5 | 21313 |
| 55 | 1 | 4 | 313 |
| 56 | 1 | 5 | 211 |
| 57 | 1 | 8 | 71 |
| 58 | 1 | 3 | 2011 |
| 59 | 1 | 7 | 113 |
| 60 | 74 | 9 | 6073 |
| 61 | 1 | 4 | 331 |
| 62 | 4 | 7 | 503 |
| 63 | 1 | 5 | 223 |
| 64 | 1 | 9 | 71 |
| 65 | 1 | 8 | 101 |
| 66 | 1 | 9 | 73 |
| 67 | 1 | 3 | 2111 |
| 68 | 1 | 5 | 233 |
| 69 | 2 | 9 | 163 |
| 70 | 10 | 9 | 857 |
| 71 | 1 | 4 | 1013 |
| 72 | 559 | 5 | 2241443 |
| 73 | 1 | 4 | 1021 |
| 74 | 4 | 5 | 2141 |
| 75 | 1 | 8 | 113 |
| 76 | 4 | 7 | 613 |
| 77 | 1 | 4 | 1031 |
| 78 | 11 | 9 | 1153 |
| 79 | 1 | 3 | 2221 |
| 80 | 68 | 7 | 21601 |
| 81 | 1 | 5 | 311 |
| 82 | 1 | 9 | 101 |
| 83 | 1 | 4 | 1103 |
| 84 | 1 | 9 | 103 |
| 85 | 1 | 7 | 151 |
| 86 | 2 | 3 | 20101 |
| 87 | 1 | 6 | 223 |
| 88 | 1 | 9 | 107 |
| 89 | 1 | 2 | 1011001 |

Therefore, no positive integer k less than 90 possesses the property “a(kn) = 0 for all positive integers n.” Combined with the previous section, 90 is the smallest such integer. We have not exhaustively classified which integers other than 90 possess this property.

Lean: `a_90_minimal`.

## 4. Sufficient Conditions for Residue Classes

Let R(N) be defined as satisfying all four of the following conditions:

1. $N \mod 2 = 0$.
2. $N \mod 5 \in \{0, 2, 4\}$.
3. $N \mod 9 \in \{0, 2, 5, 6, 8\}$, or $N \mod 9 = 4$ and $N \mod 7 = 0$.
4. N mod 3 = 0, or N mod 7 ∈ {0, 2, 4, 5, 6}.

If N ≥ 10 and R(N), then T_b(N) ≥ 10. The following proper divisors exist.

| Base b | Reason |
|---|---|
| 2, 4, 6, 8, 10 | Divisible by 2 due to the congruences in Condition 1 and Modulo 2. |
| 3 | If N mod 3 is 0 or 2, the last digit is even. If it is 1, the usual remainders 0, 2, 5, 6, and 8 from Condition 3 do not apply because they leave a remainder of 0 or 2 when divided by 3. Therefore, N mod 9 = 4 and N mod 7 = 0. Since 10 ≡ 3 (mod 7), it is divisible by 7. |
| 5 | By Condition 2, the last digit is even. |
| 7 | If N mod 3 = 0, then by the congruence modulo 3, it is divisible by 3. Otherwise, by Condition 4, the last digit is 0, 2, 4, 5, or 6, so it is divisible by 2 or 5. |
| 9 | By Condition 3, the last digit is 0, 2, 4, 5, 6, or 8, so it is divisible by 2 or 5. |

Therefore, a(N) = 0. We do not claim the converse. We also do not remove the restriction that N ≥ 10 (e.g., N = 2).

Lean: `a_residue_zero`.

## 5. Period and Number of Residue Classes

Since 2, 3, 5, 7, and 9 are all divisors of 630, R(N) depends only on N mod 630. Therefore, 630 is a period.

2, 5, 7, and 9 are pairwise coprime and their product is 630. By the Chinese Remainder Theorem, each tuple of four remainders corresponds to exactly one integer from 0 to 629. There is one allowed remainder modulo 2 and three allowed remainders modulo 5.

The number of pairs for remainders 9 and 7 is as follows:

| N mod 9 | Number of allowed N mod 7 values |
|---|---:|
| 0, 6 | 7 each |
| 2, 5, 8 | 5 each |
| 4 | 1 |
| Others | 0 |

Therefore, 1 × 3 × (2 × 7 + 3 × 5 + 1) = 90.

Regarding the smallest period, R(0), R(314), and R(112) hold. Using Lean’s finite certificate, we have verified that for all k such that 1 ≤ k < 630, at least one of R(k), R(314 + k), and R(112 + k) does not hold. Therefore, such k values are not periods. Combined with the fact that 630 is a period, the minimum period is 630. This is a period of R, not a period of the sequence a.

Lean: `residue_mod`, `residue_period`, `residue_count`, `no_small_shift_certificate`, `residue_period_minimal`.

Translated with DeepL.com (free version)

## 6. Natural Density (Derivation Using Standard Mathematics)

Let X be a positive integer, and write X = 630q + r (0 ≤ r < 630). The number of integers N such that 0 ≤ N < X and R(N) holds is 90q + e (0 ≤ e ≤ 90). Dividing by X as X → ∞ yields 90/630 = 1/7. The finite number of exceptions where N < 10 do not affect the density.

Therefore, the lower density of the set of integers for which a(N) = 0 is at least 1/7. This proof does not determine whether a natural density exists for all zeros, nor what its value might be.

This limit has not been formalized in Lean.

Translated with DeepL.com (free version)

