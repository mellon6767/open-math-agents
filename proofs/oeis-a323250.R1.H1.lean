import OMAReductions.R_oeis_a323250_R1
import Mathlib

-- Step oeis-a323250.R1.H1: local bounds for a dominating prime power in a solution.
-- Credit: @mellon6767
-- Model: deepseek-flash

/-!
Step `oeis-a323250.R1.H1` of reduction `oeis-a323250.R1`.

`H1` says: for a prime `p`, `e >= 2`, `r >= 2`, `p ∤ r`, if `p^e * r` satisfies the A323250
congruence `(p^e*r)^3 ≡ tau [MOD sigma]`, then
  (a) `p^2 < r^3`,
  (b) `e < 3t + 7` whenever `r <= 2^t`,
  (c) `p^(e-2) * r^3 ≡ tau [MOD sigma(p^e)]`.

Part (c) is `local_reduced` from the reduction file itself.  Parts (a) and (b) are proved below,
together with the lemmas they need (multiplicativity of `sigma` and `tau` for coprime factors,
`sigma(p^n)` and `tau(p^n)` in closed form, three conversion lemmas between `Nat.ModEq` and
divisibility, and the arithmetic bound `2^k < k + t + 4 -> k < 2t + 4`).

Method for (a): the congruence gives `sigma(p^e) | p^(e-2) r^3 - (e+1) tau(r)`.  If `r^3 < p^2`
then both sides are smaller than `sigma(p^e)`, so they are equal.  For `e = 2` this reads
`r^3 = 3 tau(r) <= 3r`, forcing `r^2 <= 3`; for `e >= 3` it gives `p^(e-2) r^2 <= e+1` together
with `r^(3(e-2)) < (p^(e-2))^2`, hence `r^(3e-2) < (e+1)^2`, impossible since
`(e+1)^2 <= 2^(3e-2) <= r^(3e-2)`.  The boundary case `r^3 = p^2` is excluded because a prime
square is never a perfect cube.

Method for (b): from the same congruence one gets `r^3 ≡ (e+1) tau(r) p^3 (mod sigma(p^e))`.
If `r^3 > (e+1) tau(r) p^3` the difference is either zero (which forces `p^3 | r^3`, hence `p | r`)
or at least `sigma(p^e) > p^e`, so `2^(3t) >= r^3 > p^e >= 2^e` and `e < 3t`.  Otherwise
`p^e < (e+1) tau(r) p^3`, so `p^(e-3) < (e+1) tau(r) <= (e+1) 2^t` and `2^(e-3) < (e+1) 2^t`,
which gives `e < 3t+7` by the arithmetic lemma.
-/
namespace A323250

open Nat

theorem even_card_divisors {n : ℕ} (hn : 0 < n) (hnsq : ∀ m : ℕ, n ≠ m ^ 2) :
    Even n.divisors.card := by
  classical
  set f : ℕ → ℕ := fun d => n / d with hf
  have hmem : ∀ d ∈ n.divisors, f d ∈ n.divisors := by
    intro d hd
    obtain ⟨hdiv, hne⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv, hne⟩
  have hinv : ∀ d ∈ n.divisors, f (f d) = d := by
    intro d hd
    obtain ⟨hdiv, -⟩ := Nat.mem_divisors.mp hd
    simp only [hf]
    exact Nat.div_div_self hdiv hn.ne'
  set A : Finset ℕ := n.divisors.filter (fun d => d * d < n) with hA
  set B : Finset ℕ := n.divisors.filter (fun d => n < d * d) with hB
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun d _ => f d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hddiv, hdlt⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hddiv).1
      have hfdvd : f d ∣ n := Nat.div_dvd_of_dvd hdvd
      have hfpos : 0 < f d := Nat.pos_of_dvd_of_pos hfdvd hn
      have hmul : d * f d = n := by
        simp only [hf]
        exact Nat.mul_div_cancel' hdvd
      have hgt : d < f d := by
        have h2 : d * d < d * f d := by rw [hmul]; exact hdlt
        exact Nat.lt_of_mul_lt_mul_left h2
      refine Finset.mem_filter.mpr ⟨hmem d hddiv, ?_⟩
      have h3 : d * f d < f d * f d := Nat.mul_lt_mul_of_pos_right hgt hfpos
      rw [hmul] at h3
      exact h3
    · intro a ha b hb hab
      have hfa : f (f a) = a := hinv a (Finset.mem_filter.mp ha).1
      have hfb : f (f b) = b := hinv b (Finset.mem_filter.mp hb).1
      rw [← hfa, ← hfb, hab]
    · intro b hb
      obtain ⟨hbdiv, hbgt⟩ := Finset.mem_filter.mp hb
      have hbvd : b ∣ n := (Nat.mem_divisors.mp hbdiv).1
      have hfbvd : f b ∣ n := Nat.div_dvd_of_dvd hbvd
      have hfpos : 0 < f b := Nat.pos_of_dvd_of_pos hfbvd hn
      have hmul : b * f b = n := by
        simp only [hf]
        exact Nat.mul_div_cancel' hbvd
      have hlt : f b < b := by
        have h2 : f b * b < b * b := by rw [Nat.mul_comm (f b) b, hmul]; exact hbgt
        exact Nat.lt_of_mul_lt_mul_right h2
      have h3 : f b * f b < b * f b := Nat.mul_lt_mul_of_pos_right hlt hfpos
      rw [hmul] at h3
      refine ⟨f b, Finset.mem_filter.mpr ⟨hmem b hbdiv, h3⟩, ?_⟩
      exact hinv b hbdiv
  have hunion : A ∪ B = n.divisors := by
    ext d
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro hd
      have hne : d * d ≠ n := fun he => hnsq d (by rw [pow_two]; exact he.symm)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨hd, h⟩
  have hdisj : Disjoint A B := by
    rw [hA, hB, Finset.disjoint_filter]
    intro d _ h1 h2
    omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hAB]
  exact ⟨B.card, rfl⟩

/-- A sum of odd numbers over a finset of even cardinality is even. -/
theorem even_sum_of_odd {s : Finset ℕ} (h : ∀ d ∈ s, Odd d) (hc : Even s.card) :
    Even (s.sum id) := by
  have hcast : ((s.sum id : ℕ) : ZMod 2) = ((s.card : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    trans ∑ d ∈ s, (1 : ZMod 2)
    · refine Finset.sum_congr rfl ?_
      intro d hd
      obtain ⟨m, hm⟩ := h d hd
      change ((d : ℕ) : ZMod 2) = 1
      rw [hm]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2]
      ring
    · simp
  have hzero : ((s.card : ℕ) : ZMod 2) = 0 := by
    obtain ⟨m, hm⟩ := hc
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, h2, zero_mul]
  have h0 : ((s.sum id : ℕ) : ZMod 2) = 0 := by rw [hcast, hzero]
  have hdvd : 2 ∣ s.sum id := by
    simpa using (CharP.cast_eq_zero_iff (ZMod 2) 2 (s.sum id)).mp h0
  exact Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hdvd)

/-- `odd - even` is odd, when the even summand is smaller. -/
theorem odd_sub_even {a b : ℕ} (ha : Odd a) (hb : Even b) (h : b ≤ a) : Odd (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hyx : y ≤ x := by omega
  exact ⟨x - y, by omega⟩

/-- Reduction of the conjecture: an odd solution is a perfect square. -/
theorem odd_solution_is_square {k : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hcong : k ^ 3 ≡ k.divisors.card [MOD k.divisors.sum id]) :
    ∃ m : ℕ, k = m ^ 2 := by
  by_contra hnsq
  have hnsq' : ∀ m : ℕ, k ≠ m ^ 2 := fun m hm => hnsq ⟨m, hm⟩
  have hpos : 0 < k := by omega
  have hτeven : Even k.divisors.card := even_card_divisors hpos hnsq'
  have hσeven : Even (k.divisors.sum id) := by
    refine even_sum_of_odd ?_ hτeven
    intro d hd
    exact Odd.of_dvd_nat hodd (Nat.mem_divisors.mp hd).1
  -- `1` and `k` are divisors, so `sigma > tau`
  have hsubset : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxk
    · rw [hx1]; exact Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
    · rw [hxk]; exact Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have hle : ({1, k} : Finset ℕ).sum id ≤ k.divisors.sum id :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro i _ _; exact Nat.zero_le i)
  have hpair : ({1, k} : Finset ℕ).sum id = 1 + k := by
    rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega)]
    simp
  have hτle : k.divisors.card ≤ k := Nat.card_divisors_le_self k
  have hle' : 1 + k ≤ k.divisors.sum id := by rw [← hpair]; exact hle
  have hτltσ : k.divisors.card < k.divisors.sum id := by omega
  have hmod : k ^ 3 % k.divisors.sum id = k.divisors.card := by
    have h1 : k.divisors.card % k.divisors.sum id = k.divisors.card :=
      Nat.mod_eq_of_lt hτltσ
    have := hcong
    unfold Nat.ModEq at this
    rw [h1] at this
    exact this
  have hτle3 : k.divisors.card ≤ k ^ 3 := by
    have h1 : k.divisors.card ≤ k := Nat.card_divisors_le_self k
    have h2 : k ≤ k ^ 3 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact le_trans h1 h2
  have hdvd : k.divisors.sum id ∣ k ^ 3 - k.divisors.card := by
    refine ⟨k ^ 3 / k.divisors.sum id, ?_⟩
    have hdecomp : k ^ 3 = k.divisors.sum id * (k ^ 3 / k.divisors.sum id) +
        k ^ 3 % k.divisors.sum id := (Nat.div_add_mod _ _).symm
    rw [hmod] at hdecomp
    omega
  have hodd3 : Odd (k ^ 3) := by
    have h3 : Odd (k * k * k) := (hodd.mul hodd).mul hodd
    simpa [pow_succ, pow_two, mul_assoc] using h3
  have hoddb : Odd (k ^ 3 - k.divisors.card) := odd_sub_even hodd3 hτeven hτle3
  have hσodd : Odd (k.divisors.sum id) := Odd.of_dvd_nat hoddb hdvd
  obtain ⟨r, hr⟩ := hσeven
  obtain ⟨s, hs⟩ := hσodd
  omega



/-- For an odd prime `p`, `k = p^2` never satisfies the A323250 congruence. -/
theorem prime_square_no_solution {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ (p ^ 2) ^ 3 ≡ (p ^ 2).divisors.card [MOD (p ^ 2).divisors.sum id] := by
  have hpos : 0 < p := by omega
  have hσ : (p ^ 2).divisors.sum id = p ^ 2 + p + 1 := by
    rw [Nat.divisors_prime_pow hp 2, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  have hτ : (p ^ 2).divisors.card = 3 := by
    rw [Nat.divisors_prime_pow hp 2, Finset.card_map]
    simp
  have hσbig : 13 ≤ (p ^ 2).divisors.sum id := by
    rw [hσ]; nlinarith
  -- `sigma | p^3 - 1` because `p^3 - 1 = (p-1) * (p^2 + p + 1)`
  have hfac : (p - 1) * (p ^ 2 + p + 1) = p ^ 3 - 1 := by
    rw [Nat.sub_mul]
    have h2 : p * (p ^ 2 + p + 1) = p ^ 3 + p ^ 2 + p := by ring
    have h3 : 1 * (p ^ 2 + p + 1) = p ^ 2 + p + 1 := by ring
    rw [h2, h3]
    omega
  have hσdvd : (p ^ 2).divisors.sum id ∣ p ^ 3 - 1 := by
    rw [hσ]
    exact ⟨p - 1, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨q, hq⟩ := hσdvd
  -- `p^3 = sigma * q + 1`, hence `sigma | p^6 - 1`
  have hp3 : p ^ 3 = (p ^ 2).divisors.sum id * q + 1 := by
    rw [← hq]
    have h1 : 1 ≤ p ^ 3 := by
      have h0 : 0 < p ^ 3 := by positivity
      omega
    omega
  have h6 : (p ^ 2).divisors.sum id ∣ p ^ 6 - 1 := by
    refine ⟨(p ^ 2).divisors.sum id * q ^ 2 + 2 * q, ?_⟩
    have hsq : p ^ 6 = (p ^ 3) ^ 2 := by ring
    rw [hsq, hp3]
    have hexp : ((p ^ 2).divisors.sum id * q + 1) ^ 2 =
        (p ^ 2).divisors.sum id * ((p ^ 2).divisors.sum id * q ^ 2 + 2 * q) + 1 := by ring
    rw [hexp]
    omega
  -- the hypothesis, rewritten: `sigma | p^6 - 3`
  intro h
  have hbig : 3 < (p ^ 2).divisors.sum id := by omega
  have hmod : p ^ 6 % (p ^ 2).divisors.sum id = 3 := by
    have hh := h
    have h1 : (p ^ 2) ^ 3 = p ^ 6 := by ring
    rw [h1, hτ] at hh
    unfold Nat.ModEq at hh
    rwa [Nat.mod_eq_of_lt hbig] at hh
  have h3 : (p ^ 2).divisors.sum id ∣ p ^ 6 - 3 := by
    refine ⟨p ^ 6 / (p ^ 2).divisors.sum id, ?_⟩
    have hdec : p ^ 6 = (p ^ 2).divisors.sum id * (p ^ 6 / (p ^ 2).divisors.sum id) +
        p ^ 6 % ((p ^ 2).divisors.sum id) := (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  have h2 : (p ^ 2).divisors.sum id ∣ 2 := by
    have h := Nat.dvd_sub h6 h3
    have hp6 : 3 ≤ p ^ 6 := by nlinarith
    have he : p ^ 6 - 1 - (p ^ 6 - 3) = 2 := by omega
    rwa [he] at h
  have hle : (p ^ 2).divisors.sum id ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega


theorem sq_add_sq_add_one_dvd {q : ℕ} (hq : 2 ≤ q) : q ^ 2 + q + 1 ∣ q ^ 3 - 1 := by
  have hfac : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
    rw [Nat.sub_mul]
    have h2 : q * (q ^ 2 + q + 1) = q ^ 3 + q ^ 2 + q := by ring
    have h3 : 1 * (q ^ 2 + q + 1) = q ^ 2 + q + 1 := by ring
    rw [h2, h3]
    omega
  exact ⟨q - 1, by rw [mul_comm]; exact hfac.symm⟩

theorem cube_modEq_one {q : ℕ} (hq : 2 ≤ q) : q ^ 3 ≡ 1 [MOD (q ^ 2 + q + 1)] := by
  obtain ⟨c, hc⟩ := sq_add_sq_add_one_dvd hq
  have hpos : 1 ≤ q ^ 3 := by
    have : 0 < q ^ 3 := by positivity
    omega
  unfold Nat.ModEq
  have hlt : 1 < q ^ 2 + q + 1 := by nlinarith
  rw [Nat.mod_eq_of_lt hlt]
  have hq3 : q ^ 3 = (q ^ 2 + q + 1) * c + 1 := by omega
  rw [hq3, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Size step: if `q > p^3` then `q^2 + q + 1` cannot divide `p^6 - 9`. -/
theorem window_lemma {p q : ℕ} (hp : 3 ≤ p) (hbig : p ^ 3 < q) :
    ¬ (q ^ 2 + q + 1) ∣ p ^ 6 - 9 := by
  intro h
  have hp6 : 0 < p ^ 6 - 9 := by
    have h729 : (3 : ℕ) ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp 6
    norm_num at h729
    omega
  have hle := Nat.le_of_dvd hp6 h
  have hq1 : p ^ 3 + 1 ≤ q := by omega
  have hsq : p ^ 6 < q ^ 2 := by
    have hexp : (p ^ 3 + 1) ^ 2 = p ^ 6 + 2 * p ^ 3 + 1 := by ring
    have h1 : p ^ 6 < (p ^ 3 + 1) ^ 2 := by omega
    have h2 : (p ^ 3 + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq1 2
    omega
  omega

/-! ### Multiplicativity over `p^2 * q^2` -/

theorem sigma_prime_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ 2 * q ^ 2).divisors.sum id = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
  have hcop : (p ^ 2).Coprime (q ^ 2) := by
    have hpq : p.Coprime q := by
      rw [Nat.coprime_primes hp hq]
      exact hne
    exact hpq.pow 2 2
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change ∑ x ∈ ((p ^ 2).divisors ×ˢ (q ^ 2).divisors).attach,
      (x : ℕ × ℕ).1 * (x : ℕ × ℕ).2 = (p ^ 2 + p + 1) * (q ^ 2 + q + 1)
  rw [Finset.sum_attach (f := fun y : ℕ × ℕ => y.1 * y.2)]
  rw [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [Nat.divisors_prime_pow hp 2, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  · rw [Nat.divisors_prime_pow hq 2, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring

theorem card_prime_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ 2 * q ^ 2).divisors.card = 9 := by
  have hcop : (p ^ 2).Coprime (q ^ 2) := by
    have hpq : p.Coprime q := by
      rw [Nat.coprime_primes hp hq]
      exact hne
    exact hpq.pow 2 2
  rw [Nat.Coprime.divisors_mul hcop, Finset.card_map, Finset.card_attach, Finset.card_product]
  rw [Nat.divisors_prime_pow hp 2, Nat.divisors_prime_pow hq 2]
  simp

/-! ### The transfer step for `k = p^2 q^2` -/

/-- For distinct odd primes with `q > p^3`, `k = p^2 q^2` is never a solution. -/
theorem two_prime_window {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (hbig : p ^ 3 < q) :
    ¬ (p ^ 2 * q ^ 2) ^ 3 ≡ (p ^ 2 * q ^ 2).divisors.card [MOD
      (p ^ 2 * q ^ 2).divisors.sum id] := by
  intro h
  have hσ := sigma_prime_sq_mul hp hq hne
  have hτ := card_prime_sq_mul hp hq hne
  have hσq : (q ^ 2).divisors.sum id = q ^ 2 + q + 1 := by
    rw [Nat.divisors_prime_pow hq 2, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  have hσbig : 9 < (p ^ 2 * q ^ 2).divisors.sum id := by
    rw [hσ]
    nlinarith
  -- (1) the congruence gives `sigma(k) | k^3 - 9`
  have hmod : (p ^ 2 * q ^ 2) ^ 3 % ((p ^ 2 * q ^ 2).divisors.sum id) = 9 := by
    have hh := h
    rw [hτ] at hh
    unfold Nat.ModEq at hh
    rwa [Nat.mod_eq_of_lt hσbig] at hh
  have h1 : (p ^ 2 * q ^ 2).divisors.sum id ∣ (p ^ 2 * q ^ 2) ^ 3 - 9 := by
    refine ⟨(p ^ 2 * q ^ 2) ^ 3 / ((p ^ 2 * q ^ 2).divisors.sum id), ?_⟩
    have hdec : (p ^ 2 * q ^ 2) ^ 3 = ((p ^ 2 * q ^ 2).divisors.sum id) *
        ((p ^ 2 * q ^ 2) ^ 3 / ((p ^ 2 * q ^ 2).divisors.sum id)) +
        (p ^ 2 * q ^ 2) ^ 3 % ((p ^ 2 * q ^ 2).divisors.sum id) := (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  -- (2) `sigma(q^2) | sigma(k)`
  have hσdvd : (q ^ 2).divisors.sum id ∣ (p ^ 2 * q ^ 2).divisors.sum id := by
    rw [hσ, hσq]
    exact ⟨p ^ 2 + p + 1, by ring⟩
  have h2 : (q ^ 2).divisors.sum id ∣ (p ^ 2 * q ^ 2) ^ 3 - 9 := hσdvd.trans h1
  -- (3) `sigma(q^2) | q^3 - 1`, hence `| k^3 - p^6`
  have hq3dvd : (q ^ 2).divisors.sum id ∣ q ^ 3 - 1 := by
    rw [hσq]; exact sq_add_sq_add_one_dvd hq.two_le
  obtain ⟨c, hc⟩ := hq3dvd
  rw [hσq] at hc
  have hq3pos : 1 ≤ q ^ 3 := by
    have h : 0 < q ^ 3 := pow_pos hq.pos 3
    omega
  have hq3 : q ^ 3 = (q ^ 2 + q + 1) * c + 1 := by omega
  have hk3 : (p ^ 2 * q ^ 2) ^ 3 = p ^ 6 * q ^ 6 := by ring
  have hq6 : q ^ 6 = (q ^ 2 + q + 1) * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c) + 1 := by
    have hsq : q ^ 6 = (q ^ 3) ^ 2 := by ring
    rw [hsq, hq3]
    ring
  have h3 : (q ^ 2).divisors.sum id ∣ (p ^ 2 * q ^ 2) ^ 3 - p ^ 6 := by
    refine ⟨p ^ 6 * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c), ?_⟩
    have hkey : (p ^ 2 * q ^ 2) ^ 3 =
        (q ^ 2).divisors.sum id * (p ^ 6 * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c)) + p ^ 6 := by
      rw [hk3, hσq, hq6]
      ring
    omega
  -- (4) subtract to get `sigma(q^2) | p^6 - 9`
  have h4 : (q ^ 2).divisors.sum id ∣ p ^ 6 - 9 := by
    have hsub := Nat.dvd_sub h2 h3
    have heq : ((p ^ 2 * q ^ 2) ^ 3 - 9) - ((p ^ 2 * q ^ 2) ^ 3 - p ^ 6) = p ^ 6 - 9 := by
      have hp6ge : 9 ≤ p ^ 6 := by
        have h729 : (3 : ℕ) ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp3 6
        norm_num at h729
        omega
      have hp2 : 9 ≤ p ^ 2 := by nlinarith
      have hq2 : 1 ≤ q ^ 2 := by
        have h0 : 0 < q ^ 2 := by
          have hqpos : 0 < q := hq.pos
          positivity
        omega
      have hpq : 9 ≤ p ^ 2 * q ^ 2 := by
        calc 9 ≤ p ^ 2 := hp2
          _ = p ^ 2 * 1 := (mul_one _).symm
          _ ≤ p ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ hq2
      have hk : 9 ≤ (p ^ 2 * q ^ 2) ^ 3 := by
        have h1 : p ^ 2 * q ^ 2 ≤ (p ^ 2 * q ^ 2) ^ 3 := by
          calc p ^ 2 * q ^ 2 = (p ^ 2 * q ^ 2) ^ 1 := (pow_one _).symm
            _ ≤ (p ^ 2 * q ^ 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      have hq6one : 1 ≤ q ^ 6 := by
        have h : 0 < q ^ 6 := by
          have hqpos : 0 < q := hq.pos
          positivity
        omega
      have hXY : p ^ 6 ≤ (p ^ 2 * q ^ 2) ^ 3 := by
        rw [hk3]
        calc p ^ 6 = p ^ 6 * 1 := (mul_one _).symm
          _ ≤ p ^ 6 * q ^ 6 := Nat.mul_le_mul_left _ hq6one
      have hsplit : (p ^ 2 * q ^ 2) ^ 3 - 9 = ((p ^ 2 * q ^ 2) ^ 3 - p ^ 6) + (p ^ 6 - 9) := by omega
      have hX : (p ^ 2 * q ^ 2) ^ 3 - 9 ≥ (p ^ 2 * q ^ 2) ^ 3 - p ^ 6 := by omega
      omega
    rwa [heq] at hsub
  -- (5) contradict the size lemma
  have hwin := window_lemma hp3 hbig
  rw [← hσq] at hwin
  exact hwin h4



theorem prime_pow_four_no_solution {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ (p ^ 4) ^ 3 ≡ (p ^ 4).divisors.card [MOD (p ^ 4).divisors.sum id] := by
  have hσ : (p ^ 4).divisors.sum id = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    rw [Nat.divisors_prime_pow hp 4, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  have hτ : (p ^ 4).divisors.card = 5 := by
    rw [Nat.divisors_prime_pow hp 4, Finset.card_map]
    simp
  -- `sigma | p^5 - 1`
  have hfac : (p - 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = p ^ 5 - 1 := by
    rw [Nat.sub_mul]
    have h2 : p * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p := by ring
    have h3 : 1 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by ring
    rw [h2, h3]
    omega
  have hσdvd : (p ^ 4).divisors.sum id ∣ p ^ 5 - 1 := by
    rw [hσ]
    exact ⟨p - 1, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨c, hc⟩ := hσdvd
  rw [hσ] at hc
  have hp5pos : 1 ≤ p ^ 5 := by
    have h : 0 < p ^ 5 := pow_pos hp.pos 5
    omega
  have hp5 : p ^ 5 = (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * c + 1 := by omega
  -- `sigma | p^12 - p^2`
  have h12 : (p ^ 4).divisors.sum id ∣ (p ^ 4) ^ 3 - p ^ 2 := by
    refine ⟨c * p ^ 2 * (p ^ 5 + 1), ?_⟩
    have hkey : (p ^ 4) ^ 3 - p ^ 2 = (p ^ 5 - 1) * p ^ 2 * (p ^ 5 + 1) := by
      have h1 : (p ^ 4) ^ 3 = (p ^ 5) ^ 2 * p ^ 2 := by ring
      rw [h1]
      have h3 : (p ^ 5) ^ 2 * p ^ 2 - p ^ 2 = ((p ^ 5) ^ 2 - 1) * p ^ 2 := by
        rw [Nat.sub_mul, one_mul]
      have h2 : ((p ^ 5) ^ 2 - 1) * p ^ 2 = (p ^ 5 - 1) * (p ^ 5 + 1) * p ^ 2 := by
        congr 1
        have h := Nat.sq_sub_sq (p ^ 5) 1
        simpa [mul_comm] using h
      rw [h3, h2]
      ring
    rw [hkey, hσ, hc]
    ring
  -- the congruence gives `sigma | p^12 - 5`
  intro h
  have hσbig : 5 < (p ^ 4).divisors.sum id := by
    rw [hσ]; nlinarith
  have h5dvd : (p ^ 4).divisors.sum id ∣ p ^ 12 - 5 := by
    have hmod : p ^ 12 % ((p ^ 4).divisors.sum id) = 5 := by
      have hh := h
      have hk : (p ^ 4) ^ 3 = p ^ 12 := by ring
      rw [hk, hτ] at hh
      unfold Nat.ModEq at hh
      rwa [Nat.mod_eq_of_lt hσbig] at hh
    refine ⟨p ^ 12 / ((p ^ 4).divisors.sum id), ?_⟩
    have hdec : p ^ 12 = ((p ^ 4).divisors.sum id) *
        (p ^ 12 / ((p ^ 4).divisors.sum id)) + p ^ 12 % ((p ^ 4).divisors.sum id) :=
      (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  -- subtract
  have hp2ge : 5 ≤ p ^ 2 := by nlinarith
  have h12ge : p ^ 2 ≤ p ^ 12 := by
    have h1 : p ^ 2 ≤ p ^ 12 := by
      calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
        _ ≤ p ^ 2 * (p ^ 10) := by
          have : 1 ≤ p ^ 10 := by
            have h : 0 < p ^ 10 := pow_pos hp.pos 10
            omega
          exact Nat.mul_le_mul_left _ this
        _ = p ^ 12 := by ring
    exact h1
  have hsub := Nat.dvd_sub h5dvd h12
  rw [show (p ^ 4) ^ 3 = p ^ 12 from by ring] at hsub
  have heq : p ^ 12 - 5 - (p ^ 12 - p ^ 2) = p ^ 2 - 5 := by
    have hsplit : p ^ 12 - 5 = (p ^ 12 - p ^ 2) + (p ^ 2 - 5) := by omega
    omega
  rw [heq] at hsub
  -- size contradiction
  have hlt : p ^ 2 - 5 < (p ^ 4).divisors.sum id := by
    rw [hσ]
    have hp4 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2gt : 5 < p ^ 2 := by nlinarith
  have hpos : 0 < p ^ 2 - 5 := by omega
  have := Nat.le_of_dvd hpos hsub
  omega



theorem prime_pow_six_no_solution {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ (p ^ 6) ^ 3 ≡ (p ^ 6).divisors.card [MOD (p ^ 6).divisors.sum id] := by
  have hσ : (p ^ 6).divisors.sum id = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    rw [Nat.divisors_prime_pow hp 6, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  have hτ : (p ^ 6).divisors.card = 7 := by
    rw [Nat.divisors_prime_pow hp 6, Finset.card_map]
    simp
  have hfac : (p - 1) * (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = p ^ 7 - 1 := by
    rw [Nat.sub_mul]
    have h2 : p * (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) =
        p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p := by ring
    have h3 : 1 * (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) =
        p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by ring
    rw [h2, h3]
    omega
  have hσdvd : (p ^ 6).divisors.sum id ∣ p ^ 7 - 1 := by
    rw [hσ]
    exact ⟨p - 1, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨c, hc⟩ := hσdvd
  rw [hσ] at hc
  have hp7pos : 1 ≤ p ^ 7 := by
    have h : 0 < p ^ 7 := pow_pos hp.pos 7
    omega
  have hp7 : p ^ 7 = (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * c + 1 := by omega
  -- `sigma | p^18 - p^4`
  have h18 : (p ^ 6).divisors.sum id ∣ (p ^ 6) ^ 3 - p ^ 4 := by
    refine ⟨c * p ^ 4 * (p ^ 7 + 1), ?_⟩
    have hkey : (p ^ 6) ^ 3 - p ^ 4 = (p ^ 7 - 1) * p ^ 4 * (p ^ 7 + 1) := by
      have h1 : (p ^ 6) ^ 3 = (p ^ 7) ^ 2 * p ^ 4 := by ring
      rw [h1]
      have h3 : (p ^ 7) ^ 2 * p ^ 4 - p ^ 4 = ((p ^ 7) ^ 2 - 1) * p ^ 4 := by
        rw [Nat.sub_mul, one_mul]
      have h2 : ((p ^ 7) ^ 2 - 1) * p ^ 4 = (p ^ 7 - 1) * (p ^ 7 + 1) * p ^ 4 := by
        congr 1
        have h := Nat.sq_sub_sq (p ^ 7) 1
        simpa [mul_comm] using h
      rw [h3, h2]
      ring
    rw [hkey, hσ, hc]
    ring
  intro h
  have hσbig : 7 < (p ^ 6).divisors.sum id := by
    rw [hσ]
    have h1 : (3 : ℕ) ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp3 6
    norm_num at h1
    omega
  have h7dvd : (p ^ 6).divisors.sum id ∣ p ^ 18 - 7 := by
    have hmod : p ^ 18 % ((p ^ 6).divisors.sum id) = 7 := by
      have hh := h
      have hk : (p ^ 6) ^ 3 = p ^ 18 := by ring
      rw [hk, hτ] at hh
      unfold Nat.ModEq at hh
      rwa [Nat.mod_eq_of_lt hσbig] at hh
    refine ⟨p ^ 18 / ((p ^ 6).divisors.sum id), ?_⟩
    have hdec : p ^ 18 = ((p ^ 6).divisors.sum id) *
        (p ^ 18 / ((p ^ 6).divisors.sum id)) + p ^ 18 % ((p ^ 6).divisors.sum id) :=
      (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  have hsub := Nat.dvd_sub h7dvd h18
  rw [show (p ^ 6) ^ 3 = p ^ 18 from by ring] at hsub
  have hp4ge : 7 ≤ p ^ 4 := by
    have h1 : (3 : ℕ) ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
    norm_num at h1
    omega
  have h18ge : p ^ 18 ≥ p ^ 4 := by
    have hp4 : p ^ 4 ≤ p ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have heq : p ^ 18 - 7 - (p ^ 18 - p ^ 4) = p ^ 4 - 7 := by
    have hsplit : p ^ 18 - 7 = (p ^ 18 - p ^ 4) + (p ^ 4 - 7) := by omega
    omega
  rw [heq] at hsub
  have hlt : p ^ 4 - 7 < (p ^ 6).divisors.sum id := by
    rw [hσ]
    have hp46 : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp4gt : 7 < p ^ 4 := by nlinarith
  have hpos : 0 < p ^ 4 - 7 := by omega
  have := Nat.le_of_dvd hpos hsub
  omega



theorem three_pow_gt_linear {a : ℕ} (ha : 3 ≤ a) : 2 * a + 1 < 3 ^ (2 * a - 3) := by
  have key : ∀ b : ℕ, 2 * b + 7 < 27 * 9 ^ b := by
    intro b
    induction b with
    | zero => norm_num
    | succ n ih =>
        have hpow : (9 : ℕ) ^ (n + 1) = 9 * 9 ^ n := by ring
        rw [hpow]
        have hpos : 0 < 9 ^ n := pow_pos (by norm_num) n
        nlinarith
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  have hb : 2 * (b + 3) + 1 = 2 * b + 7 := by ring
  have hb2 : 2 * (b + 3) - 3 = 2 * b + 3 := by omega
  rw [hb, hb2]
  have hconv : (3 : ℕ) ^ (2 * b + 3) = 27 * 9 ^ b := by
    have h1 : (3 : ℕ) ^ (2 * b + 3) = 3 ^ 3 * (3 ^ 2) ^ b := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have h2 : (3 : ℕ) ^ 3 = 27 := by norm_num
    have h3 : ((3 : ℕ) ^ 2) = 9 := by norm_num
    rw [h1, h2, h3]
  rw [hconv]
  exact key b

/-- The same bound with base `p ≥ 3`, in the form needed for the size contradiction. -/
theorem pow_gt_linear {p a : ℕ} (hp : 3 ≤ p) (ha : 3 ≤ a) :
    2 * a + 1 < p ^ (2 * a - 3) := by
  have h1 : (3 : ℕ) ^ (2 * a - 3) ≤ p ^ (2 * a - 3) := Nat.pow_le_pow_left hp _
  have h2 := three_pow_gt_linear ha
  omega


theorem geom_sum_mul_add (p : ℕ) (hp : 1 ≤ p) : ∀ n : ℕ,
    (∑ i ∈ Finset.range (n + 1), p ^ i) * (p - 1) + 1 = p ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp
      omega
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mul]
      have hB : p ^ (k + 2) = p ^ (k + 1) * p := by rw [pow_succ]
      rw [hB]
      have hmul : p ^ (k + 1) * (p - 1) = p ^ (k + 1) * p - p ^ (k + 1) := by
        rw [Nat.mul_sub, mul_one]
      have hpk : 1 ≤ p ^ (k + 1) := by
        have h0 : 0 < p := by omega
        have h1 : 0 < p ^ (k + 1) := pow_pos h0 _
        omega
      have hyz : p ^ (k + 1) ≤ p ^ (k + 1) * p := by
        calc p ^ (k + 1) = p ^ (k + 1) * 1 := (mul_one _).symm
          _ ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left _ hp
      rw [hmul]
      omega

/-- Consequently `p^(n+1) - 1` is divisible by the geometric sum. -/
theorem geom_sum_dvd (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), p ^ i) ∣ p ^ (n + 1) - 1 := by
  have h := geom_sum_mul_add p hp n
  refine ⟨p - 1, ?_⟩
  omega


theorem sigma_prime_pow_eq (p a : ℕ) (hp : p.Prime) :
    (p ^ (2 * a)).divisors.sum id = ∑ i ∈ Finset.range (2 * a + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp (2 * a), Finset.sum_map]
  rfl

/-- The number of divisors of `p^(2a)`. -/
theorem card_prime_pow_eq (p a : ℕ) (hp : p.Prime) :
    (p ^ (2 * a)).divisors.card = 2 * a + 1 := by
  rw [Nat.divisors_prime_pow hp (2 * a), Finset.card_map]
  simp

/-- `p^(2a)` is strictly smaller than the divisor sum `sigma(p^(2a))`. -/
theorem pow_lt_sigma (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    p ^ (2 * a) < (p ^ (2 * a)).divisors.sum id := by
  rw [sigma_prime_pow_eq p a hp]
  have hmem : 2 * a ∈ Finset.range (2 * a + 1) := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0mem : 0 ∈ (Finset.range (2 * a + 1)).erase (2 * a) := by
    rw [Finset.mem_erase, Finset.mem_range]
    constructor
    · omega
    · omega
  have hle : p ^ 0 ≤ ∑ i ∈ (Finset.range (2 * a + 1)).erase (2 * a), p ^ i := by
    refine Finset.single_le_sum (f := fun i => p ^ i) ?_ h0mem
    intro i _
    positivity
  have hpos : p ^ 0 = 1 := by simp
  omega

/-- `sigma(p^(2a))` divides `p^(2a+1) - 1`. -/
theorem sigma_dvd (p a : ℕ) (hp : p.Prime) :
    (p ^ (2 * a)).divisors.sum id ∣ p ^ (2 * a + 1) - 1 := by
  rw [sigma_prime_pow_eq p a hp]
  exact geom_sum_dvd p hp.one_le (2 * a)


theorem prime_pow_ge_three {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 3 ≤ a) :
    ¬ (p ^ (2 * a)) ^ 3 ≡ (p ^ (2 * a)).divisors.card [MOD (p ^ (2 * a)).divisors.sum id] := by
  intro h
  have ha1 : 1 ≤ a := by omega
  have hσ : (p ^ (2 * a)).divisors.sum id = ∑ i ∈ Finset.range (2 * a + 1), p ^ i :=
    sigma_prime_pow_eq p a hp
  have hτ : (p ^ (2 * a)).divisors.card = 2 * a + 1 := card_prime_pow_eq p a hp
  obtain ⟨c, hc⟩ := sigma_dvd p a hp
  rw [hσ] at hc
  have h1pos : 1 ≤ p ^ (2 * a + 1) := by
    have h0 : 0 < p ^ (2 * a + 1) := pow_pos hp.pos _
    omega
  have hp2a1 : p ^ (2 * a + 1) = (∑ i ∈ Finset.range (2 * a + 1), p ^ i) * c + 1 := by omega
  -- sigma | p^(6a+3) - 1
  have h63 : (p ^ (2 * a)).divisors.sum id ∣ p ^ (6 * a + 3) - 1 := by
    rw [hσ]
    refine ⟨(∑ i ∈ Finset.range (2 * a + 1), p ^ i) ^ 2 * c ^ 3 +
      3 * (∑ i ∈ Finset.range (2 * a + 1), p ^ i) * c ^ 2 + 3 * c, ?_⟩
    have hexp : p ^ (6 * a + 3) = (p ^ (2 * a + 1)) ^ 3 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hexp, hp2a1]
    have hkey : ((∑ i ∈ Finset.range (2 * a + 1), p ^ i) * c + 1) ^ 3 =
        (∑ i ∈ Finset.range (2 * a + 1), p ^ i) *
          ((∑ i ∈ Finset.range (2 * a + 1), p ^ i) ^ 2 * c ^ 3 +
            3 * (∑ i ∈ Finset.range (2 * a + 1), p ^ i) * c ^ 2 + 3 * c) + 1 := by ring
    omega
  -- the congruence gives sigma | p^(6a) - (2a+1)
  have hσbig : 2 * a + 1 < (p ^ (2 * a)).divisors.sum id := by
    have h1 := pow_lt_sigma p a hp ha1
    have h2 := pow_gt_linear hp3 ha
    have h3 : p ^ (2 * a - 3) ≤ p ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmod : p ^ (6 * a) % ((p ^ (2 * a)).divisors.sum id) = 2 * a + 1 := by
    have hh := h
    have hk : (p ^ (2 * a)) ^ 3 = p ^ (6 * a) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hk, hτ] at hh
    unfold Nat.ModEq at hh
    rwa [Nat.mod_eq_of_lt hσbig] at hh
  have h6a : (p ^ (2 * a)).divisors.sum id ∣ p ^ (6 * a) - (2 * a + 1) := by
    refine ⟨p ^ (6 * a) / ((p ^ (2 * a)).divisors.sum id), ?_⟩
    have hdec : p ^ (6 * a) = ((p ^ (2 * a)).divisors.sum id) *
        (p ^ (6 * a) / ((p ^ (2 * a)).divisors.sum id)) +
        p ^ (6 * a) % ((p ^ (2 * a)).divisors.sum id) := (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  -- sigma | p^(6a+3) - p^3 (2a+1)
  have hmul : (p ^ (2 * a)).divisors.sum id ∣
      p ^ (6 * a + 3) - p ^ 3 * (2 * a + 1) := by
    obtain ⟨d, hd⟩ := h6a
    refine ⟨p ^ 3 * d, ?_⟩
    have hsplit : p ^ (6 * a + 3) = p ^ 3 * p ^ (6 * a) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hsplit]
    have hfact : p ^ 3 * p ^ (6 * a) - p ^ 3 * (2 * a + 1) =
        p ^ 3 * (p ^ (6 * a) - (2 * a + 1)) := by
      rw [Nat.mul_sub]
    rw [hfact, hd]
    ring
  -- subtract
  have hfinal : (p ^ (2 * a)).divisors.sum id ∣ p ^ 3 * (2 * a + 1) - 1 := by
    have hsub := Nat.dvd_sub h63 hmul
    have hYX : p ^ 3 * (2 * a + 1) ≤ p ^ (6 * a + 3) := by
      have h1 := pow_gt_linear hp3 ha
      have h2 : p ^ (2 * a - 3) ≤ p ^ (6 * a) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : p ^ 3 * (2 * a + 1) < p ^ 3 * p ^ (6 * a) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos 3)
      have h4 : p ^ 3 * p ^ (6 * a) = p ^ (6 * a + 3) := by
        rw [← pow_add]
        congr 1
        ring
      omega
    have hY : 1 ≤ p ^ 3 * (2 * a + 1) := by
      have h1 : 0 < p ^ 3 := pow_pos hp.pos 3
      have h2 : 0 < 2 * a + 1 := by omega
      have h3 : 0 < p ^ 3 * (2 * a + 1) := Nat.mul_pos h1 h2
      omega
    have heq : (p ^ (6 * a + 3) - 1) - (p ^ (6 * a + 3) - p ^ 3 * (2 * a + 1)) =
        p ^ 3 * (2 * a + 1) - 1 := by omega
    rwa [heq] at hsub
  -- size contradiction
  have hlt : p ^ 3 * (2 * a + 1) - 1 < (p ^ (2 * a)).divisors.sum id := by
    have h1 := pow_gt_linear hp3 ha
    have hsplit : p ^ (2 * a) = p ^ 3 * p ^ (2 * a - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : p ^ 3 * (2 * a + 1) < p ^ (2 * a) := by
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left h1 (pow_pos hp.pos 3)
    have h3 := pow_lt_sigma p a hp ha1
    omega
  have hpos : 0 < p ^ 3 * (2 * a + 1) - 1 := by
    have h1 : 27 ≤ p ^ 3 := by
      have h := Nat.pow_le_pow_left hp3 3
      simpa using h
    have h2 : 1 ≤ 2 * a + 1 := by omega
    have h3 : 27 ≤ p ^ 3 * (2 * a + 1) := by
      calc 27 ≤ p ^ 3 := h1
        _ = p ^ 3 * 1 := (mul_one _).symm
        _ ≤ p ^ 3 * (2 * a + 1) := Nat.mul_le_mul_left _ h2
    omega
  have hle := Nat.le_of_dvd hpos hfinal
  omega




theorem sigma_prime_pow_mul {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ m * q ^ n).divisors.sum id =
      (∑ i ∈ Finset.range (m + 1), p ^ i) * (∑ j ∈ Finset.range (n + 1), q ^ j) := by
  have hcop : (p ^ m).Coprime (q ^ n) := by
    have hpq : p.Coprime q := by
      rw [Nat.coprime_primes hp hq]
      exact hne
    exact hpq.pow m n
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change ∑ x ∈ ((p ^ m).divisors ×ˢ (q ^ n).divisors).attach,
      (x : ℕ × ℕ).1 * (x : ℕ × ℕ).2 =
      (∑ i ∈ Finset.range (m + 1), p ^ i) * (∑ j ∈ Finset.range (n + 1), q ^ j)
  rw [Finset.sum_attach (f := fun y : ℕ × ℕ => y.1 * y.2)]
  rw [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  congr 1
  · rw [Nat.divisors_prime_pow hp m, Finset.sum_map]
    rfl
  · rw [Nat.divisors_prime_pow hq n, Finset.sum_map]
    rfl

/-- Divisor count of `p^m * q^n` for distinct primes. -/
theorem card_prime_pow_mul {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ m * q ^ n).divisors.card = (m + 1) * (n + 1) := by
  have hcop : (p ^ m).Coprime (q ^ n) := by
    have hpq : p.Coprime q := by
      rw [Nat.coprime_primes hp hq]
      exact hne
    exact hpq.pow m n
  rw [Nat.Coprime.divisors_mul hcop, Finset.card_map, Finset.card_attach, Finset.card_product]
  rw [Nat.divisors_prime_pow hp m, Nat.divisors_prime_pow hq n]
  simp


/-- For `a >= 1`, `3 * (2a+1) < 3^(6a)`. -/
theorem lin_lt_pow (a : ℕ) (ha : 1 ≤ a) : 3 * (2 * a + 1) < 3 ^ (6 * a) := by
  induction a with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num
      · have ihn := ih h
        have hpow : (3 : ℕ) ^ (6 * (n + 1)) = 3 ^ 6 * 3 ^ (6 * n) := by
          rw [← pow_add]
          congr 1
          ring
        rw [hpow]
        nlinarith

/-- For `k = p^(2a) q^2` with `p < q`, the larger prime must satisfy `q < p^(3a)`. -/
theorem two_prime_general {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (ha : 1 ≤ a) (hbig : p ^ (3 * a) < q) :
    ¬ (p ^ (2 * a) * q ^ 2) ^ 3 ≡ (p ^ (2 * a) * q ^ 2).divisors.card [MOD
      (p ^ (2 * a) * q ^ 2).divisors.sum id] := by
  intro h
  have hσ := sigma_prime_pow_mul hp hq hne (m := 2 * a) (n := 2)
  have hτ := card_prime_pow_mul hp hq hne (m := 2 * a) (n := 2)
  have hσq : (q ^ 2).divisors.sum id = q ^ 2 + q + 1 := by
    rw [Nat.divisors_prime_pow hq 2, Finset.sum_map]
    simp [Finset.sum_range_succ]
    ring
  have hk3 : (p ^ (2 * a) * q ^ 2) ^ 3 = p ^ (6 * a) * q ^ 6 := by ring
  have hK : 3 * (2 * a + 1) < p ^ (6 * a) := by
    have h1 : (3 : ℕ) ^ (6 * a) ≤ p ^ (6 * a) := Nat.pow_le_pow_left hp3 _
    have h2 : 3 * (2 * a + 1) < (3 : ℕ) ^ (6 * a) := lin_lt_pow a ha
    omega
  have hσbig : 3 * (2 * a + 1) < (p ^ (2 * a) * q ^ 2).divisors.sum id := by
    rw [hσ]
    have hsum1 : 1 ≤ ∑ i ∈ Finset.range (2 * a + 1), p ^ i := by
      have hmem : 0 ∈ Finset.range (2 * a + 1) := by simp
      have h := Finset.single_le_sum (f := fun i => p ^ i) (s := Finset.range (2 * a + 1))
        (by intro i _; positivity) hmem
      simpa using h
    have hB1 : 1 ≤ ∑ j ∈ Finset.range (2 + 1), q ^ j := by
      have hmem : 0 ∈ Finset.range (2 + 1) := by simp
      have h := Finset.single_le_sum (f := fun j => q ^ j) (s := Finset.range (2 + 1))
        (by intro j _; positivity) hmem
      simpa using h
    have hq2big : q ^ 2 + q + 1 = ∑ j ∈ Finset.range (2 + 1), q ^ j := by
      simp [Finset.sum_range_succ]
      ring
    have h1 : 3 * (2 * a + 1) < q ^ 2 := by
      have hq3a : p ^ (3 * a) + 1 ≤ q := by omega
      have hexp : (p ^ (3 * a) + 1) ^ 2 = p ^ (6 * a) + 2 * p ^ (3 * a) + 1 := by
        have h : (p ^ (3 * a)) ^ 2 = p ^ (6 * a) := by
          rw [← pow_mul]
          congr 1
          ring
        have h1 : (p ^ (3 * a) + 1) ^ 2 = (p ^ (3 * a)) ^ 2 + 2 * p ^ (3 * a) + 1 := by ring
        omega
      have h2 : p ^ (6 * a) < (p ^ (3 * a) + 1) ^ 2 := by omega
      have h3 : (p ^ (3 * a) + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3a 2
      omega
    have hBB : q ^ 2 < ∑ j ∈ Finset.range (2 + 1), q ^ j := by
      rw [← hq2big]
      omega
    nlinarith [hsum1, hB1]
  -- congruence gives sigma | k^3 - 3(2a+1)
  have hmod : (p ^ (2 * a) * q ^ 2) ^ 3 % ((p ^ (2 * a) * q ^ 2).divisors.sum id) =
      3 * (2 * a + 1) := by
    have hh := h
    rw [hτ] at hh
    unfold Nat.ModEq at hh
    have h3 : (2 * a + 1) * (2 + 1) = 3 * (2 * a + 1) := by ring
    rw [h3] at hh
    rw [Nat.mod_eq_of_lt hσbig] at hh
    exact hh
  have h1 : (p ^ (2 * a) * q ^ 2).divisors.sum id ∣
      (p ^ (2 * a) * q ^ 2) ^ 3 - 3 * (2 * a + 1) := by
    refine ⟨(p ^ (2 * a) * q ^ 2) ^ 3 / ((p ^ (2 * a) * q ^ 2).divisors.sum id), ?_⟩
    have hdec : (p ^ (2 * a) * q ^ 2) ^ 3 = ((p ^ (2 * a) * q ^ 2).divisors.sum id) *
        ((p ^ (2 * a) * q ^ 2) ^ 3 / ((p ^ (2 * a) * q ^ 2).divisors.sum id)) +
        (p ^ (2 * a) * q ^ 2) ^ 3 % ((p ^ (2 * a) * q ^ 2).divisors.sum id) :=
      (Nat.div_add_mod _ _).symm
    rw [hmod] at hdec
    omega
  -- sigma(q^2) divides sigma(k)
  have hσdvd : (q ^ 2).divisors.sum id ∣ (p ^ (2 * a) * q ^ 2).divisors.sum id := by
    rw [hσ, hσq]
    have hB : ∑ j ∈ Finset.range (2 + 1), q ^ j = q ^ 2 + q + 1 := by
      simp [Finset.sum_range_succ]
      ring
    rw [hB]
    exact ⟨∑ i ∈ Finset.range (2 * a + 1), p ^ i, mul_comm _ _⟩
  have h2 : (q ^ 2).divisors.sum id ∣ (p ^ (2 * a) * q ^ 2) ^ 3 - 3 * (2 * a + 1) :=
    hσdvd.trans h1
  -- sigma(q^2) | q^3 - 1, hence | k^3 - p^(6a)
  have hq3dvd : (q ^ 2).divisors.sum id ∣ q ^ 3 - 1 := by
    rw [hσq]; exact sq_add_sq_add_one_dvd hq.two_le
  obtain ⟨c, hc⟩ := hq3dvd
  rw [hσq] at hc
  have hq3pos : 1 ≤ q ^ 3 := by
    have h : 0 < q ^ 3 := pow_pos hq.pos 3
    omega
  have hq3 : q ^ 3 = (q ^ 2 + q + 1) * c + 1 := by omega
  have hq6 : q ^ 6 = (q ^ 2 + q + 1) * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c) + 1 := by
    have hsq : q ^ 6 = (q ^ 3) ^ 2 := by ring
    rw [hsq, hq3]
    ring
  have h3 : (q ^ 2).divisors.sum id ∣ (p ^ (2 * a) * q ^ 2) ^ 3 - p ^ (6 * a) := by
    refine ⟨p ^ (6 * a) * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c), ?_⟩
    have hkey : (p ^ (2 * a) * q ^ 2) ^ 3 =
        (q ^ 2).divisors.sum id * (p ^ (6 * a) * ((q ^ 2 + q + 1) * c ^ 2 + 2 * c)) +
        p ^ (6 * a) := by
      rw [hk3, hσq, hq6]
      ring
    omega
  -- subtract
  have h4 : (q ^ 2).divisors.sum id ∣ p ^ (6 * a) - 3 * (2 * a + 1) := by
    have hsub := Nat.dvd_sub h2 h3
    rw [hk3] at hsub
    have hY : 3 * (2 * a + 1) ≤ p ^ (6 * a) := by omega
    have hq6one : 1 ≤ q ^ 6 := by
      have h : 0 < q ^ 6 := pow_pos hq.pos 6
      omega
    have hXq : p ^ (6 * a) ≤ p ^ (6 * a) * q ^ 6 := by
      calc p ^ (6 * a) = p ^ (6 * a) * 1 := (mul_one _).symm
        _ ≤ p ^ (6 * a) * q ^ 6 := Nat.mul_le_mul_left _ hq6one
    have heq : (p ^ (6 * a) * q ^ 6 - 3 * (2 * a + 1)) -
        (p ^ (6 * a) * q ^ 6 - p ^ (6 * a)) = p ^ (6 * a) - 3 * (2 * a + 1) := by omega
    rwa [heq] at hsub
  -- size contradiction
  have hq3a : p ^ (3 * a) + 1 ≤ q := by omega
  have hsq : p ^ (6 * a) < q ^ 2 := by
    have hexp : (p ^ (3 * a) + 1) ^ 2 = p ^ (6 * a) + 2 * p ^ (3 * a) + 1 := by
      have h : (p ^ (3 * a)) ^ 2 = p ^ (6 * a) := by
        rw [← pow_mul]
        congr 1
        ring
      have h1 : (p ^ (3 * a) + 1) ^ 2 = (p ^ (3 * a)) ^ 2 + 2 * p ^ (3 * a) + 1 := by ring
      omega
    have h1 : p ^ (6 * a) < (p ^ (3 * a) + 1) ^ 2 := by omega
    have h2 : (p ^ (3 * a) + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3a 2
    omega
  have hlt : p ^ (6 * a) - 3 * (2 * a + 1) < (q ^ 2).divisors.sum id := by
    rw [hσq]; omega
  have hpos : 0 < p ^ (6 * a) - 3 * (2 * a + 1) := by omega
  have hle := Nat.le_of_dvd hpos h4
  omega


/-- `2a + 1 <= p^(2a)` for odd primes and `a >= 1`. -/
theorem lin_le_pow (p a : ℕ) (hp : 3 ≤ p) (ha : 1 ≤ a) : 2 * a + 1 ≤ p ^ (2 * a) := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    · -- a = 1: 3 <= p^2
      have h2 : p ^ 2 = p * p := by ring
      rw [h2]
      nlinarith
    · -- a = 2: 5 <= p^4
      have hp2 : 9 ≤ p ^ 2 := by nlinarith
      have : p ^ 4 = p ^ 2 * p ^ 2 := by ring
      rw [this]
      nlinarith
  · have h1 := pow_gt_linear hp h
    have h2 : p ^ (2 * a - 3) ≤ p ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    omega


/-- `k = p^(2a) q^(2b)` is never a solution when `q > p^(3a)` and `T <= q^(2b-3)`,
where `T = (2a+1)(2b+1)`. -/
theorem two_prime_general_b {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hbig : p ^ (3 * a) < q ^ b)
    (hT : (2 * a + 1) * (2 * b + 1) ≤ q ^ (2 * b - 3)) :
    ¬ (p ^ (2 * a) * q ^ (2 * b)) ^ 3 ≡ (p ^ (2 * a) * q ^ (2 * b)).divisors.card
      [MOD (p ^ (2 * a) * q ^ (2 * b)).divisors.sum id] := by
  intro h
  set T := (2 * a + 1) * (2 * b + 1) with hTdef
  set K := p ^ (2 * a) * q ^ (2 * b) with hKdef
  have hσ := sigma_prime_pow_mul hp hq hne (m := 2 * a) (n := 2 * b)
  have hτ := card_prime_pow_mul hp hq hne (m := 2 * a) (n := 2 * b)
  have hσq : (q ^ (2 * b)).divisors.sum id = ∑ i ∈ Finset.range (2 * b + 1), q ^ i :=
    sigma_prime_pow_eq q b hq
  have hσqgt : q ^ (2 * b) < (q ^ (2 * b)).divisors.sum id := pow_lt_sigma q b hq hb
  -- sigma(q^2b) divides sigma(K)
  have hσdvd : (q ^ (2 * b)).divisors.sum id ∣ K.divisors.sum id := by
    rw [hKdef, hσ, hσq]
    exact ⟨∑ i ∈ Finset.range (2 * a + 1), p ^ i, mul_comm _ _⟩
  -- K^3 = T mod sigma(q^2b)
  have hmodq : K ^ 3 ≡ T [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hK : K ^ 3 ≡ T [MOD K.divisors.sum id] := by
      rw [hτ] at h; exact h
    exact hK.of_dvd hσdvd
  -- q^(2b+1) = 1 mod sigma(q^2b)
  have h1mod : q ^ (2 * b + 1) ≡ 1 [MOD (q ^ (2 * b)).divisors.sum id] := by
    obtain ⟨c, hc⟩ := sigma_dvd q b hq
    rw [hσq] at hc
    unfold Nat.ModEq
    rw [hσq]
    have hpos : 1 ≤ q ^ (2 * b + 1) := by
      have h0 : 0 < q ^ (2 * b + 1) := pow_pos hq.pos _
      omega
    have heq : q ^ (2 * b + 1) = (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c + 1 := by omega
    have hlt : 1 < ∑ i ∈ Finset.range (2 * b + 1), q ^ i := by
      have hmem : 1 ∈ Finset.range (2 * b + 1) := by
        rw [Finset.mem_range]; omega
      have h1 : q ≤ ∑ i ∈ Finset.range (2 * b + 1), q ^ i := by
        simpa using (Finset.single_le_sum (f := fun i => q ^ i) (by intro i _; positivity) hmem)
      have hq2 : 2 ≤ q := hq.two_le
      omega
    rw [heq]
    rw [show (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c + 1 =
        1 + (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c by ring]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  -- q^3 K^3 = p^(6a) mod sigma(q^2b)
  have hq3mod : q ^ 3 * K ^ 3 ≡ p ^ (6 * a) [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hK3 : q ^ 3 * K ^ 3 = p ^ (6 * a) * (q ^ (2 * b + 1)) ^ 3 := by
      rw [hKdef]
      have h1 : (p ^ (2 * a) * q ^ (2 * b)) ^ 3 = (p ^ (2 * a)) ^ 3 * (q ^ (2 * b)) ^ 3 := by ring
      rw [h1]
      have h2 : (p ^ (2 * a)) ^ 3 = p ^ (6 * a) := by
        rw [← pow_mul]; congr 1; ring
      have h3 : (q ^ (2 * b)) ^ 3 = q ^ (6 * b) := by
        rw [← pow_mul]; congr 1; ring
      have h4 : (q ^ (2 * b + 1)) ^ 3 = q ^ (6 * b + 3) := by
        rw [← pow_mul]; congr 1; ring
      rw [h2, h3, h4]
      rw [show q ^ 3 * (p ^ (6 * a) * q ^ (6 * b)) = p ^ (6 * a) * (q ^ 3 * q ^ (6 * b)) by ring]
      rw [← pow_add]
      congr 2
      ring
    rw [hK3]
    have hpow : (q ^ (2 * b + 1)) ^ 3 ≡ 1 [MOD (q ^ (2 * b)).divisors.sum id] := by
      have := h1mod.pow 3
      simpa using this
    have hm := hpow.mul_left (p ^ (6 * a))
    simpa using hm
  -- so q^3 T = p^(6a) mod sigma(q^2b)
  have hfinal : q ^ 3 * T ≡ p ^ (6 * a) [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hm := hmodq.mul_left (q ^ 3)
    exact hm.symm.trans hq3mod
  -- bounds
  have hb2 : 2 ≤ b := by
    by_contra hc
    push_neg at hc
    have hb1 : b = 1 := by omega
    rw [hb1] at hT
    norm_num at hT
    have hT9 : 9 ≤ T := by rw [hTdef]; nlinarith
    omega
  have hqTlt : q ^ 3 * T < (q ^ (2 * b)).divisors.sum id := by
    have h1 : q ^ 3 * T ≤ q ^ (2 * b) := by
      have h2 : q ^ 3 * T ≤ q ^ 3 * q ^ (2 * b - 3) := Nat.mul_le_mul_left _ hT
      have h3 : q ^ 3 * q ^ (2 * b - 3) = q ^ (2 * b) := by
        rw [← pow_add]
        congr 1
        omega
      omega
    omega
  have hplt : p ^ (6 * a) < (q ^ (2 * b)).divisors.sum id := by
    have h1 : p ^ (6 * a) < q ^ (2 * b) := by
      have e1 : p ^ (6 * a) = (p ^ (3 * a)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      have e2 : q ^ (2 * b) = (q ^ b) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      rw [e1, e2]
      exact Nat.pow_lt_pow_left hbig (by norm_num : (2 : ℕ) ≠ 0)
    omega
  -- equal
  have heq : q ^ 3 * T = p ^ (6 * a) := by
    unfold Nat.ModEq at hfinal
    rwa [Nat.mod_eq_of_lt hqTlt, Nat.mod_eq_of_lt hplt] at hfinal
  -- contradiction: q^3 | p^(6a)
  have hdvd : q ^ 3 ∣ p ^ (6 * a) := by
    rw [← heq]
    exact dvd_mul_right _ _
  have hqdvdp : q ∣ p := by
    have h1 : q ∣ p ^ (6 * a) := dvd_trans (dvd_pow_self q (by norm_num : 3 ≠ 0)) hdvd
    exact hq.dvd_of_dvd_pow h1
  have hqeq : q = p := by
    rcases (Nat.dvd_prime hp).mp hqdvdp with h1 | h1
    · exact absurd h1 hq.ne_one
    · exact h1
  exact hne hqeq.symm


/-- `6k + 21 <= 27 * 9^k`. -/
theorem three_mul_bound_aux : ∀ k : ℕ, 6 * k + 21 ≤ 27 * 9 ^ k := by
  intro k
  induction k with
  | zero => norm_num
  | succ n ih =>
      have h9 : (9 : ℕ) ^ (n + 1) = 9 * 9 ^ n := by ring
      rw [h9]
      nlinarith

/-- `3 * (2b + 1) <= 3^(2b - 3)` for `b >= 3`. -/
theorem three_mul_bound : ∀ b : ℕ, 3 ≤ b → 3 * (2 * b + 1) ≤ 3 ^ (2 * b - 3) := by
  intro b hb
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  have hrew : 3 * (2 * (k + 3) + 1) = 6 * k + 21 := by ring
  rw [hrew]
  have hb2 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
  rw [hb2]
  have hconv : (3 : ℕ) ^ (2 * k + 3) = 27 * 9 ^ k := by
    have h1 : (3 : ℕ) ^ (2 * k + 3) = 3 ^ 3 * (3 ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have h2 : (3 : ℕ) ^ 3 = 27 := by norm_num
    have h3 : ((3 : ℕ) ^ 2) = 9 := by norm_num
    rw [h1, h2, h3]
  rw [hconv]
  exact three_mul_bound_aux k

set_option maxHeartbeats 1000000 in
/-- For `b >= 3` and odd primes `p < q`, `k = p^2 * q^(2b)` is never a solution of A323250. -/
theorem two_prime_sq_high_power {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hp3 : 3 ≤ p) (hb : 3 ≤ b) :
    ¬ (p ^ 2 * q ^ (2 * b)) ^ 3 ≡ (p ^ 2 * q ^ (2 * b)).divisors.card
      [MOD (p ^ 2 * q ^ (2 * b)).divisors.sum id] := by
  have hb1 : 1 ≤ b := by omega
  have hbig : p ^ (3 * 1) < q ^ b := by
    have h1 : p ^ 3 ≤ p ^ b := Nat.pow_le_pow_right hp.one_le (by omega)
    have h2 : p ^ b < q ^ b := Nat.pow_lt_pow_left hlt (by omega : b ≠ 0)
    show p ^ 3 < q ^ b
    omega
  have hT : (2 * 1 + 1) * (2 * b + 1) ≤ q ^ (2 * b - 3) := by
    have h1 : 3 * (2 * b + 1) ≤ 3 ^ (2 * b - 3) := three_mul_bound b hb
    have h2 : (3 : ℕ) ^ (2 * b - 3) ≤ q ^ (2 * b - 3) :=
      Nat.pow_le_pow_left (by omega : 3 ≤ q) (2 * b - 3)
    omega
  exact two_prime_general_b hp hq (by omega) hp3 (le_refl 1) hb1 hbig hT
set_option maxHeartbeats 1000000 in
/-- For odd primes `p < q`, `a >= 1` and `b > 3a`, `k = p^(2a) q^(2b)` is not a solution
whenever `(2a+1)(2b+1) <= q^(2b-3)` (in particular this covers `b >= 3` for `a = 1`). -/
theorem two_prime_high_b {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hp3 : 3 ≤ p) (ha : 1 ≤ a) (hba : 3 * a < b)
    (hT : (2 * a + 1) * (2 * b + 1) ≤ q ^ (2 * b - 3)) :
    ¬ (p ^ (2 * a) * q ^ (2 * b)) ^ 3 ≡ (p ^ (2 * a) * q ^ (2 * b)).divisors.card
      [MOD (p ^ (2 * a) * q ^ (2 * b)).divisors.sum id] := by
  have hbig : p ^ (3 * a) < q ^ b := by
    have h1 : p ^ (3 * a) < q ^ (3 * a) :=
      Nat.pow_lt_pow_left hlt (by omega : 3 * a ≠ 0)
    have h2 : q ^ (3 * a) < q ^ b := Nat.pow_lt_pow_right (by omega : 1 < q) hba
    omega
  exact two_prime_general_b hp hq (by omega) hp3 ha (by omega) hbig hT

set_option maxHeartbeats 1600000 in
/-- For distinct primes with `p^(3a) < q`, `k = p^(2a) q^(2b)` is never a solution,
for every `a, b >= 1`.  No condition on `(2a+1)(2b+1)` is needed: the key identity is
`q^(6b) = (q^(2b+1))^2 * q^(2b-2) = q^(2b-2) (mod sigma(q^(2b)))`. -/
theorem two_prime_general_sq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hbig : p ^ (3 * a) < q) :
    ¬ (p ^ (2 * a) * q ^ (2 * b)) ^ 3 ≡ (p ^ (2 * a) * q ^ (2 * b)).divisors.card
      [MOD (p ^ (2 * a) * q ^ (2 * b)).divisors.sum id] := by
  intro h
  set T := (2 * a + 1) * (2 * b + 1) with hTdef
  set K := p ^ (2 * a) * q ^ (2 * b) with hKdef
  have hσ := sigma_prime_pow_mul hp hq hne (m := 2 * a) (n := 2 * b)
  have hτ := card_prime_pow_mul hp hq hne (m := 2 * a) (n := 2 * b)
  have hσq : (q ^ (2 * b)).divisors.sum id = ∑ i ∈ Finset.range (2 * b + 1), q ^ i :=
    sigma_prime_pow_eq q b hq
  have hσqgt : q ^ (2 * b) < (q ^ (2 * b)).divisors.sum id := pow_lt_sigma q b hq hb
  have hσdvd : (q ^ (2 * b)).divisors.sum id ∣ K.divisors.sum id := by
    rw [hKdef, hσ, hσq]
    exact ⟨∑ i ∈ Finset.range (2 * a + 1), p ^ i, mul_comm _ _⟩
  have hmodq : K ^ 3 ≡ T [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hK : K ^ 3 ≡ T [MOD K.divisors.sum id] := by rw [hτ] at h; exact h
    exact hK.of_dvd hσdvd
  have h1mod : q ^ (2 * b + 1) ≡ 1 [MOD (q ^ (2 * b)).divisors.sum id] := by
    obtain ⟨c, hc⟩ := sigma_dvd q b hq
    rw [hσq] at hc
    unfold Nat.ModEq
    rw [hσq]
    have hpos : 1 ≤ q ^ (2 * b + 1) := by
      have h0 : 0 < q ^ (2 * b + 1) := pow_pos hq.pos _
      omega
    have heq : q ^ (2 * b + 1) = (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c + 1 := by omega
    have hlt : 1 < ∑ i ∈ Finset.range (2 * b + 1), q ^ i := by
      have hmem : 1 ∈ Finset.range (2 * b + 1) := by rw [Finset.mem_range]; omega
      have h1 : q ≤ ∑ i ∈ Finset.range (2 * b + 1), q ^ i := by
        simpa using (Finset.single_le_sum (f := fun i => q ^ i) (by intro i _; positivity) hmem)
      have hq2 : 2 ≤ q := hq.two_le
      omega
    rw [heq]
    rw [show (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c + 1 =
        1 + (∑ i ∈ Finset.range (2 * b + 1), q ^ i) * c by ring]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hq6 : q ^ (6 * b) ≡ q ^ (2 * b - 2) [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hsq : (q ^ (2 * b + 1)) ^ 2 ≡ 1 [MOD (q ^ (2 * b)).divisors.sum id] := by
      have hpow := h1mod.pow 2
      simpa using hpow
    have hm := hsq.mul_right (q ^ (2 * b - 2))
    have he : (q ^ (2 * b + 1)) ^ 2 * q ^ (2 * b - 2) = q ^ (6 * b) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rwa [he, one_mul] at hm
  have hK3mod : K ^ 3 ≡ p ^ (6 * a) * q ^ (2 * b - 2) [MOD (q ^ (2 * b)).divisors.sum id] := by
    have hK3 : K ^ 3 = p ^ (6 * a) * q ^ (6 * b) := by rw [hKdef]; ring
    rw [hK3]
    exact hq6.mul_left (p ^ (6 * a))
  have hfinal : p ^ (6 * a) * q ^ (2 * b - 2) ≡ T [MOD (q ^ (2 * b)).divisors.sum id] :=
    hK3mod.symm.trans hmodq
  have hA : p ^ (6 * a) * q ^ (2 * b - 2) < (q ^ (2 * b)).divisors.sum id := by
    have h1 : p ^ (6 * a) < q ^ 2 := by
      have h2 : (p ^ (3 * a)) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hbig (by norm_num : (2 : ℕ) ≠ 0)
      have h3 : (p ^ (3 * a)) ^ 2 = p ^ (6 * a) := by rw [← pow_mul]; congr 1; ring
      omega
    have h4 : p ^ (6 * a) * q ^ (2 * b - 2) < q ^ 2 * q ^ (2 * b - 2) :=
      Nat.mul_lt_mul_of_pos_right h1 (pow_pos hq.pos _)
    have h5 : q ^ 2 * q ^ (2 * b - 2) = q ^ (2 * b) := by
      rw [← pow_add]; congr 1; omega
    omega
  have hTlt : T < q ^ (2 * b) := by
    rw [hTdef]
    have h1 : 2 * a + 1 ≤ 3 ^ (2 * a) := lin_le_pow 3 a (by norm_num) ha
    have h2 : 2 * b + 1 ≤ 3 ^ (2 * b) := lin_le_pow 3 b (by norm_num) hb
    have h3 : (2 * a + 1) * (2 * b + 1) ≤ 3 ^ (2 * a) * 3 ^ (2 * b) := Nat.mul_le_mul h1 h2
    have h4 : 3 ^ (2 * a) * 3 ^ (2 * b) = 3 ^ (2 * a + 2 * b) := by rw [← pow_add]
    have h5 : 2 * a + 2 * b < 6 * a * b := by nlinarith
    have h6 : (3 : ℕ) ^ (2 * a + 2 * b) < 3 ^ (6 * a * b) := Nat.pow_lt_pow_right (by norm_num) h5
    have h7 : (3 : ℕ) ^ (6 * a * b) ≤ p ^ (6 * a * b) := Nat.pow_le_pow_left hp3 _
    have h8 : p ^ (6 * a * b) = (p ^ (3 * a)) ^ (2 * b) := by rw [← pow_mul]; congr 1; ring
    have h9 : (p ^ (3 * a)) ^ (2 * b) < q ^ (2 * b) :=
      Nat.pow_lt_pow_left hbig (by omega : 2 * b ≠ 0)
    omega
  have hB : T < (q ^ (2 * b)).divisors.sum id := by omega
  have heq : p ^ (6 * a) * q ^ (2 * b - 2) = T := by
    unfold Nat.ModEq at hfinal
    rwa [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hfinal
  have hgt : T < p ^ (6 * a) * q ^ (2 * b - 2) := by
    rw [hTdef]
    have hq3 : 3 ≤ q := by
      have h1 : p ≤ p ^ (3 * a) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (3 * a) := Nat.pow_le_pow_right hp.one_le (by omega)
      omega
    have h1 : 2 * a + 1 ≤ 3 ^ (2 * a) := lin_le_pow 3 a (by norm_num) ha
    have h2 : 2 * b + 1 ≤ 3 ^ (2 * b) := lin_le_pow 3 b (by norm_num) hb
    have h3 : (2 * a + 1) * (2 * b + 1) ≤ 3 ^ (2 * a) * 3 ^ (2 * b) := Nat.mul_le_mul h1 h2
    have h4 : 3 ^ (2 * a) * 3 ^ (2 * b) = 3 ^ (2 * a + 2 * b) := by rw [← pow_add]
    have h5 : 2 * a + 2 * b < 6 * a + 2 * b - 2 := by omega
    have h6 : (3 : ℕ) ^ (2 * a + 2 * b) < 3 ^ (6 * a + 2 * b - 2) :=
      Nat.pow_lt_pow_right (by norm_num) h5
    have h7 : (3 : ℕ) ^ (6 * a + 2 * b - 2) = 3 ^ (6 * a) * 3 ^ (2 * b - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h8 : (3 : ℕ) ^ (6 * a) * 3 ^ (2 * b - 2) ≤ p ^ (6 * a) * q ^ (2 * b - 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hp3 _) (Nat.pow_le_pow_left hq3 _)
    omega
  omega


/-- Multiplicativity of the divisor sum for coprime factors. -/
theorem sigma_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    (m * n).divisors.sum id = (m.divisors.sum id) * (n.divisors.sum id) := by
  rw [Nat.Coprime.divisors_mul h]
  rw [Finset.sum_map]
  change ∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
      (x : ℕ × ℕ).1 * (x : ℕ × ℕ).2 = (m.divisors.sum id) * (n.divisors.sum id)
  rw [Finset.sum_attach (f := fun y : ℕ × ℕ => y.1 * y.2)]
  rw [Finset.sum_product]
  rw [← Finset.sum_mul_sum]
  rfl

/-- Multiplicativity of the divisor count for coprime factors. -/
theorem card_mul_coprime {m n : ℕ} (h : m.Coprime n) :
    (m * n).divisors.card = m.divisors.card * n.divisors.card := by
  rw [Nat.Coprime.divisors_mul h, Finset.card_map, Finset.card_attach, Finset.card_product]


/-- From `a ≡ b (mod n)` and `b ≤ a` get `n ∣ a - b`. -/
theorem dvd_of_modEq_of_le {a b n : ℕ} (h : a ≡ b [MOD n]) (hba : b ≤ a) : n ∣ a - b := by
  unfold Nat.ModEq at h
  refine ⟨a / n - b / n, ?_⟩
  have h1 : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  have h2 : b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
  rw [h] at h1
  rw [Nat.mul_sub]
  omega

/-- Two numbers below the modulus that are congruent are equal. -/
theorem eq_of_modEq_of_lt {a b n : ℕ} (h : a ≡ b [MOD n]) (ha : a < n) (hb : b < n) : a = b := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- If `n` divides `a - 1`, `1 ≤ a` and `1 < n`, then `a ≡ 1 (mod n)`. -/
theorem modEq_one_of_dvd {n a : ℕ} (h : n ∣ a - 1) (ha : 1 ≤ a) (hn : 1 < n) : a ≡ 1 [MOD n] := by
  obtain ⟨c, hc⟩ := h
  have h1 : a = n * c + 1 := by omega
  unfold Nat.ModEq
  rw [h1, show n * c + 1 = 1 + n * c by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]


/-- `2k + 5 <= 2^(3k+5)`. -/
theorem two_pow_aux : ∀ k : ℕ, 2 * k + 5 ≤ 2 ^ (3 * k + 5) := by
  intro k
  induction k with
  | zero => norm_num
  | succ n ih =>
      have e : (2 : ℕ) ^ (3 * (n + 1) + 5) = 2 ^ 3 * 2 ^ (3 * n + 5) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      nlinarith

/-- `2a + 1 <= r^(3a-1)` for `a >= 1`, `r >= 2`. -/
theorem two_a_add_one_le_pow {a r : ℕ} (ha : 1 ≤ a) (hr : 2 ≤ r) :
    2 * a + 1 ≤ r ^ (3 * a - 1) := by
  rcases eq_or_lt_of_le ha with h1 | h2
  · subst h1
    have h : r ^ (3 * 1 - 1) = r ^ 2 := by norm_num
    rw [h]
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
    have h : 2 * (k + 2) + 1 = 2 * k + 5 := by ring
    have h2' : 3 * (k + 2) - 1 = 3 * k + 5 := by omega
    rw [h, h2']
    have h3 : 2 * k + 5 ≤ 2 ^ (3 * k + 5) := two_pow_aux k
    have h4 : (2 : ℕ) ^ (3 * k + 5) ≤ r ^ (3 * k + 5) := Nat.pow_le_pow_left hr _
    omega



set_option maxHeartbeats 2000000 in
/-- If `k = p^2 * r` is a solution with `p` prime, `p ∤ r`, `r >= 2` and `r^3 < p^2`
(the prime is much larger than its cofactor), that is impossible. -/
theorem large_prime_window_sq {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (hcop : p.Coprime r) (hsmall : r ^ 3 < p ^ 2)
    (hcong : (p ^ 2 * r) ^ 3 ≡ (p ^ 2 * r).divisors.card
      [MOD (p ^ 2 * r).divisors.sum id]) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr0 : 0 < r := by omega
  have hcop' : (p ^ 2).Coprime r := by
    simpa using Nat.Coprime.pow 2 1 hcop
  have hσp2 : (p ^ 2).divisors.sum id = p ^ 2 + p + 1 := by
    rw [sigma_prime_pow_eq p 1 hp]
    simp [Finset.sum_range_succ]
    ring
  have hσgt : p ^ 2 < (p ^ 2).divisors.sum id := by rw [hσp2]; nlinarith
  have hσk : (p ^ 2 * r).divisors.sum id = (p ^ 2).divisors.sum id * r.divisors.sum id :=
    sigma_mul_coprime hcop'
  have hτk : (p ^ 2 * r).divisors.card = 3 * r.divisors.card := by
    rw [card_mul_coprime hcop']
    have hc : (p ^ 2).divisors.card = 3 := by rw [card_prime_pow_eq p 1 hp]
    rw [hc]
  have hdd : (p ^ 2).divisors.sum id ∣ (p ^ 2 * r).divisors.sum id := by
    rw [hσk]; exact dvd_mul_right _ _
  -- k^3 >= 3 tau(r)
  have hTle : 3 * r.divisors.card ≤ (p ^ 2 * r) ^ 3 := by
    have h1 : r.divisors.card ≤ r := Nat.card_divisors_le_self r
    have h2 : 3 * r ≤ p ^ 2 * r := by
      have h3 : 3 ≤ p ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right r h3
    have h4 : 1 ≤ p ^ 2 * r := by
      have hx : 0 < p ^ 2 * r := by positivity
      omega
    have h5 : p ^ 2 * r ≤ (p ^ 2 * r) ^ 3 := by
      have := Nat.pow_le_pow_right h4 (by norm_num : 1 ≤ 3)
      simpa using this
    omega
  -- the congruence, as a Nat divisibility
  have hpdvd : (p ^ 2).divisors.sum id ∣ (p ^ 2 * r) ^ 3 - 3 * r.divisors.card := by
    have h1 : (p ^ 2 * r) ^ 3 ≡ 3 * r.divisors.card [MOD (p ^ 2 * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact dvd_of_modEq_of_le (h1.of_dvd hdd) hTle
  -- p^3 = 1
  have h1mod : p ^ 3 ≡ 1 [MOD (p ^ 2).divisors.sum id] := by
    have hd : (p ^ 2).divisors.sum id ∣ p ^ 3 - 1 := sigma_dvd p 1 hp
    have hp2sq : 4 ≤ p ^ 2 := by nlinarith
    exact modEq_one_of_dvd hd (Nat.one_le_pow 3 p hp.pos) (by omega)
  have h6mod : p ^ 6 ≡ 1 [MOD (p ^ 2).divisors.sum id] := by
    have h2 := h1mod.pow 2
    rwa [show (p ^ 3) ^ 2 = p ^ 6 by ring, show (1 : ℕ) ^ 2 = 1 by norm_num] at h2
  have hk3mod : (p ^ 2 * r) ^ 3 ≡ r ^ 3 [MOD (p ^ 2).divisors.sum id] := by
    rw [show (p ^ 2 * r) ^ 3 = p ^ 6 * r ^ 3 by ring]
    simpa using h6mod.mul_right (r ^ 3)
  have hlast : (p ^ 2 * r) ^ 3 ≡ 3 * r.divisors.card [MOD (p ^ 2).divisors.sum id] := by
    have h1 : (p ^ 2 * r) ^ 3 ≡ 3 * r.divisors.card [MOD (p ^ 2 * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact h1.of_dvd hdd
  have hfinal : r ^ 3 ≡ 3 * r.divisors.card [MOD (p ^ 2).divisors.sum id] :=
    hk3mod.symm.trans hlast
  -- bounds
  have hP1 : r ^ 3 < (p ^ 2).divisors.sum id := by omega
  have hTlt : 3 * r.divisors.card < (p ^ 2).divisors.sum id := by
    have h1 : 3 * r.divisors.card ≤ 3 * r := Nat.mul_le_mul_left 3 (Nat.card_divisors_le_self r)
    have h2 : 3 * r < p ^ 2 := by
      have h2a : 3 * r ≤ r ^ 3 := by
        have h3 : 3 ≤ r ^ 2 := by nlinarith
        calc 3 * r ≤ r ^ 2 * r := Nat.mul_le_mul_right r h3
          _ = r ^ 3 := by ring
      omega
    omega
  have heq : r ^ 3 = 3 * r.divisors.card := eq_of_modEq_of_lt hfinal hP1 hTlt
  have h1 : r ^ 3 ≤ 3 * r := by
    rw [heq]
    exact Nat.mul_le_mul_left 3 (Nat.card_divisors_le_self r)
  have h2 : r ^ 2 ≤ 3 := by nlinarith
  nlinarith



set_option maxHeartbeats 2400000 in
/-- If `k = p^(2a) * r` is a solution with `p` prime, `p ∤ r`, `r >= 2`, `a >= 1` and
`r^3 < p^2` (the prime is much larger than its cofactor), that is impossible. -/
theorem large_prime_window {p r a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hr : 2 ≤ r)
    (hcop : p.Coprime r) (hsmall : r ^ 3 < p ^ 2)
    (hcong : (p ^ (2 * a) * r) ^ 3 ≡ (p ^ (2 * a) * r).divisors.card
      [MOD (p ^ (2 * a) * r).divisors.sum id]) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr0 : 0 < r := by omega
  have hcop' : (p ^ (2 * a)).Coprime r := by
    simpa using Nat.Coprime.pow (2 * a) 1 hcop
  have hσp : (p ^ (2 * a)).divisors.sum id = ∑ i ∈ Finset.range (2 * a + 1), p ^ i :=
    sigma_prime_pow_eq p a hp
  have hσgt : p ^ (2 * a) < (p ^ (2 * a)).divisors.sum id := pow_lt_sigma p a hp ha
  have hσk : (p ^ (2 * a) * r).divisors.sum id
      = (p ^ (2 * a)).divisors.sum id * r.divisors.sum id := sigma_mul_coprime hcop'
  have hτk : (p ^ (2 * a) * r).divisors.card = (2 * a + 1) * r.divisors.card := by
    rw [card_mul_coprime hcop', card_prime_pow_eq p a hp]
  have hdd : (p ^ (2 * a)).divisors.sum id ∣ (p ^ (2 * a) * r).divisors.sum id := by
    rw [hσk]
    exact dvd_mul_right _ _
  have hKpos : 0 < p ^ (2 * a) * r := by positivity
  -- `r^(3a) < p^(2a)`
  have hra : r ^ (3 * a) < p ^ (2 * a) := by
    have h5 : (r ^ 3) ^ a < (p ^ 2) ^ a := Nat.pow_lt_pow_left hsmall (by omega)
    have h6 : (r ^ 3) ^ a = r ^ (3 * a) := by
      rw [← pow_mul]
    have h7 : (p ^ 2) ^ a = p ^ (2 * a) := by
      rw [← pow_mul]
    omega
  -- `(2a+1) r <= r^(3a)`
  have hTb : (2 * a + 1) * r ≤ r ^ (3 * a) := by
    have h3 : 2 * a + 1 ≤ r ^ (3 * a - 1) := two_a_add_one_le_pow ha hr
    have h4 : (2 * a + 1) * r ≤ r ^ (3 * a - 1) * r := Nat.mul_le_mul_right r h3
    have h5 : r ^ (3 * a - 1) * r = r ^ (3 * a) := by
      have e : 3 * a - 1 + 1 = 3 * a := by omega
      rw [← pow_succ, e]
    omega
  -- `k^3 >= T`
  have hTle : (2 * a + 1) * r.divisors.card ≤ (p ^ (2 * a) * r) ^ 3 := by
    have h1 : r.divisors.card ≤ r := Nat.card_divisors_le_self r
    have h2 : (2 * a + 1) * r.divisors.card ≤ (2 * a + 1) * r := Nat.mul_le_mul_left _ h1
    have h3 : p ^ (2 * a) * r ≤ (p ^ (2 * a) * r) ^ 3 := by
      have hx : 1 ≤ p ^ (2 * a) * r := by omega
      have h4 := Nat.pow_le_pow_right hx (by norm_num : 1 ≤ 3)
      simpa using h4
    have hpr : p ^ (2 * a) ≤ p ^ (2 * a) * r := by
      calc p ^ (2 * a) = p ^ (2 * a) * 1 := (mul_one _).symm
        _ ≤ p ^ (2 * a) * r := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpdvd : (p ^ (2 * a)).divisors.sum id ∣
      (p ^ (2 * a) * r) ^ 3 - (2 * a + 1) * r.divisors.card := by
    have h1 : (p ^ (2 * a) * r) ^ 3 ≡ (2 * a + 1) * r.divisors.card
        [MOD (p ^ (2 * a) * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact dvd_of_modEq_of_le (h1.of_dvd hdd) hTle
  -- `p^(2a+1) = 1`
  have h1mod : p ^ (2 * a + 1) ≡ 1 [MOD (p ^ (2 * a)).divisors.sum id] := by
    have hd : (p ^ (2 * a)).divisors.sum id ∣ p ^ (2 * a + 1) - 1 := sigma_dvd p a hp
    have hp3 : 1 ≤ p ^ (2 * a + 1) := Nat.one_le_pow _ p hp.pos
    have hgt : 1 < (p ^ (2 * a)).divisors.sum id := by omega
    exact modEq_one_of_dvd hd hp3 hgt
  -- `p^(6a) = p^(2a-2)`
  have hpow : p ^ (6 * a) ≡ p ^ (2 * a - 2) [MOD (p ^ (2 * a)).divisors.sum id] := by
    have h2 := h1mod.pow 2
    have e1 : (p ^ (2 * a + 1)) ^ 2 = p ^ (4 * a + 2) := by
      rw [← pow_mul]; congr 1; ring
    rw [e1, show (1 : ℕ) ^ 2 = 1 by norm_num] at h2
    have h3 := h2.mul_right (p ^ (2 * a - 2))
    have e2 : p ^ (4 * a + 2) * p ^ (2 * a - 2) = p ^ (6 * a) := by
      rw [← pow_add]; congr 1; omega
    rwa [e2, one_mul] at h3
  have hk3mod : (p ^ (2 * a) * r) ^ 3 ≡ p ^ (2 * a - 2) * r ^ 3
      [MOD (p ^ (2 * a)).divisors.sum id] := by
    rw [show (p ^ (2 * a) * r) ^ 3 = p ^ (6 * a) * r ^ 3 by ring]
    simpa using hpow.mul_right (r ^ 3)
  have hlast : (p ^ (2 * a) * r) ^ 3 ≡ (2 * a + 1) * r.divisors.card
      [MOD (p ^ (2 * a)).divisors.sum id] := by
    have h1 : (p ^ (2 * a) * r) ^ 3 ≡ (2 * a + 1) * r.divisors.card
        [MOD (p ^ (2 * a) * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact h1.of_dvd hdd
  have hfinal : p ^ (2 * a - 2) * r ^ 3 ≡ (2 * a + 1) * r.divisors.card
      [MOD (p ^ (2 * a)).divisors.sum id] := hk3mod.symm.trans hlast
  -- bounds
  have hP1 : p ^ (2 * a - 2) * r ^ 3 < (p ^ (2 * a)).divisors.sum id := by
    have hpos : 0 < p ^ (2 * a - 2) := pow_pos hp.pos _
    have h1 : p ^ (2 * a - 2) * r ^ 3 < p ^ (2 * a - 2) * p ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hsmall hpos
    have h2 : p ^ (2 * a - 2) * p ^ 2 = p ^ (2 * a) := by
      rw [← pow_add]; congr 1; omega
    omega
  have hTlt : (2 * a + 1) * r.divisors.card < (p ^ (2 * a)).divisors.sum id := by
    have h1 : r.divisors.card ≤ r := Nat.card_divisors_le_self r
    have h2 : (2 * a + 1) * r.divisors.card ≤ (2 * a + 1) * r := Nat.mul_le_mul_left _ h1
    have h3 : (2 * a + 1) * r ≤ r ^ (3 * a) := hTb
    have h4 : r ^ (3 * a) < p ^ (2 * a) := hra
    have h5 : p ^ (2 * a) < (p ^ (2 * a)).divisors.sum id := hσgt
    omega
  have heq : p ^ (2 * a - 2) * r ^ 3 = (2 * a + 1) * r.divisors.card :=
    eq_of_modEq_of_lt hfinal hP1 hTlt
  have hTbound : (2 * a + 1) * r.divisors.card ≤ (2 * a + 1) * r :=
    Nat.mul_le_mul_left _ (Nat.card_divisors_le_self r)
  rcases eq_or_lt_of_le ha with ha1 | ha2
  · -- a = 1
    subst ha1
    have h3 : p ^ (2 * 1 - 2) = 1 := by norm_num
    rw [h3, one_mul] at heq
    have h4 : r ^ 3 ≤ 3 * r := by rw [heq]; exact hTbound
    have h5 : r ^ 2 ≤ 3 := by nlinarith
    nlinarith
  · -- a >= 2
    have h3 : p ^ (2 * a - 2) * r ^ 3 ≤ (2 * a + 1) * r := by
      rw [heq]
      exact hTbound
    have h4 : p ^ (2 * a - 2) * r ^ 2 ≤ 2 * a + 1 := by
      have h5 : p ^ (2 * a - 2) * r ^ 2 * r = p ^ (2 * a - 2) * r ^ 3 := by ring
      have h6 : p ^ (2 * a - 2) * r ^ 2 * r ≤ (2 * a + 1) * r := by
        rw [h5]
        exact h3
      exact Nat.le_of_mul_le_mul_right h6 hr0
    have h6 : r ^ (3 * a - 3) < p ^ (2 * a - 2) := by
      have h9 : (r ^ 3) ^ (a - 1) < (p ^ 2) ^ (a - 1) :=
        Nat.pow_lt_pow_left hsmall (by omega)
      have h10 : (r ^ 3) ^ (a - 1) = r ^ (3 * (a - 1)) := by
        rw [← pow_mul]
      have h11 : (p ^ 2) ^ (a - 1) = p ^ (2 * (a - 1)) := by
        rw [← pow_mul]
      have h12 : 3 * (a - 1) = 3 * a - 3 := by omega
      have h13 : 2 * (a - 1) = 2 * a - 2 := by omega
      rw [h10, h11] at h9
      rw [h12, h13] at h9
      exact h9
    have h7 : r ^ (3 * a - 1) < 2 * a + 1 := by
      have h8 : r ^ (3 * a - 1) = r ^ (3 * a - 3) * r ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [h8]
      have hpos2 : 0 < r ^ 2 := by positivity
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h6 hpos2) h4
    have h8 : 2 * a + 1 ≤ r ^ (3 * a - 1) := two_a_add_one_le_pow (by omega) hr
    omega


/-- For a prime `p`, `p^2` is not a perfect cube. -/
theorem prime_sq_not_cube {p r : ℕ} (hp : p.Prime) : p ^ 2 ≠ r ^ 3 := by
  intro h
  have hdiv : p ∣ r ^ 3 := by
    rw [← h]
    exact dvd_pow_self p (by norm_num : 2 ≠ 0)
  have h2 : p ∣ r := hp.dvd_of_dvd_pow hdiv
  obtain ⟨s, rfl⟩ := h2
  have h3 : p ^ 2 = p ^ 3 * s ^ 3 := by
    have h4 : (p * s) ^ 3 = p ^ 3 * s ^ 3 := mul_pow p s 3
    rw [h4] at h
    exact h
  have h5 : p ^ 2 * 1 = p ^ 2 * (p * s ^ 3) := by
    calc p ^ 2 * 1 = p ^ 2 := by ring
      _ = p ^ 3 * s ^ 3 := h3
      _ = p ^ 2 * (p * s ^ 3) := by ring
  have h6 : 1 = p * s ^ 3 := by
    have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
    exact Nat.eq_of_mul_eq_mul_left hpos h5
  have h7 : p ∣ 1 := ⟨s ^ 3, by rw [← h6]⟩
  exact hp.ne_one (Nat.dvd_one.mp h7)

set_option maxHeartbeats 2400000 in
/-- Corollary of `large_prime_window`: in a solution `k = p^(2a) * r`, the cofactor always
satisfies `p^2 < r^3`.  This is conclusion (a) of the step `oeis-a323250.R1.H1` for even exponents. -/
theorem large_prime_window_ge {p r a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hr : 2 ≤ r)
    (hcop : p.Coprime r)
    (hcong : (p ^ (2 * a) * r) ^ 3 ≡ (p ^ (2 * a) * r).divisors.card
      [MOD (p ^ (2 * a) * r).divisors.sum id]) : p ^ 2 < r ^ 3 := by
  rcases lt_trichotomy (r ^ 3) (p ^ 2) with h1 | h1 | h1
  · exact absurd hcong (large_prime_window hp ha hr hcop h1)
  · exact absurd h1.symm (prime_sq_not_cube hp)
  · exact h1


/-- `sigma(p^n) = 1 + p + ... + p^n` for any exponent. -/
theorem sigma_pow_gen (p n : ℕ) (hp : p.Prime) :
    (p ^ n).divisors.sum id = ∑ i ∈ Finset.range (n + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp n, Finset.sum_map]
  rfl

/-- `tau(p^n) = n + 1` for any exponent. -/
theorem card_pow_gen (p n : ℕ) (hp : p.Prime) :
    (p ^ n).divisors.card = n + 1 := by
  rw [Nat.divisors_prime_pow hp n, Finset.card_map]
  simp

/-- `p^n < sigma(p^n)` for `n >= 1`. -/
theorem pow_lt_sigma_gen (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ n < (p ^ n).divisors.sum id := by
  rw [sigma_pow_gen p n hp]
  have hmem : n ∈ Finset.range (n + 1) := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0mem : 0 ∈ (Finset.range (n + 1)).erase n := by
    rw [Finset.mem_erase, Finset.mem_range]
    constructor
    · omega
    · omega
  have hle : p ^ 0 ≤ ∑ i ∈ (Finset.range (n + 1)).erase n, p ^ i := by
    refine Finset.single_le_sum (f := fun i => p ^ i) ?_ h0mem
    intro i _
    positivity
  have hpos : p ^ 0 = 1 := by simp
  omega

/-- `sigma(p^n)` divides `p^(n+1) - 1`. -/
theorem sigma_dvd_gen (p n : ℕ) (hp : p.Prime) :
    (p ^ n).divisors.sum id ∣ p ^ (n + 1) - 1 := by
  rw [sigma_pow_gen p n hp]
  exact geom_sum_dvd p hp.one_le n


/-- `e + 1 <= r^(e-1)` for `e >= 3`, `r >= 2`. -/
theorem e_add_one_le_pow {e r : ℕ} (he : 3 ≤ e) (hr : 2 ≤ r) : e + 1 ≤ r ^ (e - 1) := by
  have h2 : e + 1 ≤ 2 ^ (e - 1) := by
    have h3 : 3 ≤ e := he
    -- e+1 <= 2^(e-1) for e >= 3
    have h4 : ∀ k : ℕ, 3 + k + 1 ≤ 2 ^ (3 + k - 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ n ih =>
          have e1 : 3 + (n + 1) - 1 = (3 + n - 1) + 1 := by omega
          rw [e1, pow_succ]
          have e2 : 3 + (n + 1) + 1 = (3 + n + 1) + 1 := by omega
          rw [e2]
          nlinarith
    obtain ⟨k, rfl⟩ : ∃ k, e = 3 + k := ⟨e - 3, by omega⟩
    exact h4 k
  have h5 : (2 : ℕ) ^ (e - 1) ≤ r ^ (e - 1) := Nat.pow_le_pow_left hr _
  omega

set_option maxHeartbeats 2400000 in
/-- The large-prime window for exponents `e >= 3`: if `k = p^e * r` is a solution with `p`
prime, `p ∤ r`, `r >= 2` and `r^3 < p^2`, that is impossible. -/
theorem large_prime_window_e3 {p r e : ℕ} (hp : p.Prime) (he : 3 ≤ e) (hr : 2 ≤ r)
    (hcop : p.Coprime r) (hsmall : r ^ 3 < p ^ 2)
    (hcong : (p ^ e * r) ^ 3 ≡ (p ^ e * r).divisors.card
      [MOD (p ^ e * r).divisors.sum id]) : False := by
  have he1 : 1 ≤ e := by omega
  have he2 : 2 ≤ e := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hr0 : 0 < r := by omega
  have hcop' : (p ^ e).Coprime r := by
    simpa using Nat.Coprime.pow e 1 hcop
  have hσp : (p ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), p ^ i := sigma_pow_gen p e hp
  have hσgt : p ^ e < (p ^ e).divisors.sum id := pow_lt_sigma_gen p e hp he1
  have hσk : (p ^ e * r).divisors.sum id = (p ^ e).divisors.sum id * r.divisors.sum id :=
    sigma_mul_coprime hcop'
  have hτk : (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
    rw [card_mul_coprime hcop', card_pow_gen p e hp]
  have hdd : (p ^ e).divisors.sum id ∣ (p ^ e * r).divisors.sum id := by
    rw [hσk]
    exact dvd_mul_right _ _
  -- `T <= (e+1) r <= r^e < p^e`
  have hrp : r < p := by
    by_contra hc
    push_neg at hc
    have h1 : p ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hc 3
    have h2 : p ^ 3 > p ^ 2 := by
      have h3 : (2 : ℕ) ^ 3 > 2 ^ 2 := by norm_num
      calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
        _ < p ^ 2 * p := by
            have : 1 < p := by omega
            exact Nat.mul_lt_mul_of_pos_left this (by positivity)
        _ = p ^ 3 := by ring
    omega
  have hTe : (e + 1) * r ≤ r ^ e := by
    have h1 : e + 1 ≤ r ^ (e - 1) := e_add_one_le_pow he hr
    calc (e + 1) * r ≤ r ^ (e - 1) * r := Nat.mul_le_mul_right r h1
      _ = r ^ e := by rw [← pow_succ]; congr 1; omega
  have hTrp : r ^ e < p ^ e := Nat.pow_lt_pow_left hrp (by omega)
  have hTbound : (e + 1) * r.divisors.card ≤ (e + 1) * r :=
    Nat.mul_le_mul_left _ (Nat.card_divisors_le_self r)
  have hTle : (e + 1) * r.divisors.card ≤ (p ^ e * r) ^ 3 := by
    have h1 : 1 ≤ p ^ e * r := by
      have hx : 0 < p ^ e * r := by positivity
      omega
    have h2 : p ^ e * r ≤ (p ^ e * r) ^ 3 := by
      have h3 := Nat.pow_le_pow_right h1 (by norm_num : 1 ≤ 3)
      simpa using h3
    have hpE : p ^ e ≤ p ^ e * r := by
      calc p ^ e = p ^ e * 1 := (mul_one _).symm
        _ ≤ p ^ e * r := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpdvd : (p ^ e).divisors.sum id ∣ (p ^ e * r) ^ 3 - (e + 1) * r.divisors.card := by
    have h1 : (p ^ e * r) ^ 3 ≡ (e + 1) * r.divisors.card
        [MOD (p ^ e * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact dvd_of_modEq_of_le (h1.of_dvd hdd) hTle
  have h1mod : p ^ (e + 1) ≡ 1 [MOD (p ^ e).divisors.sum id] := by
    have hd : (p ^ e).divisors.sum id ∣ p ^ (e + 1) - 1 := sigma_dvd_gen p e hp
    have hp1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ p hp.pos
    have hgt : 1 < (p ^ e).divisors.sum id := by omega
    exact modEq_one_of_dvd hd hp1 hgt
  have hpow : p ^ (3 * e) ≡ p ^ (e - 2) [MOD (p ^ e).divisors.sum id] := by
    have h2 := h1mod.pow 2
    have e1 : (p ^ (e + 1)) ^ 2 = p ^ (2 * e + 2) := by
      rw [← pow_mul]; congr 1; ring
    rw [e1, show (1 : ℕ) ^ 2 = 1 by norm_num] at h2
    have h3 := h2.mul_right (p ^ (e - 2))
    have e2 : p ^ (2 * e + 2) * p ^ (e - 2) = p ^ (3 * e) := by
      rw [← pow_add]; congr 1; omega
    rwa [e2, one_mul] at h3
  have hk3mod : (p ^ e * r) ^ 3 ≡ p ^ (e - 2) * r ^ 3 [MOD (p ^ e).divisors.sum id] := by
    rw [show (p ^ e * r) ^ 3 = p ^ (3 * e) * r ^ 3 by ring]
    simpa using hpow.mul_right (r ^ 3)
  have hlast : (p ^ e * r) ^ 3 ≡ (e + 1) * r.divisors.card [MOD (p ^ e).divisors.sum id] := by
    have h1 : (p ^ e * r) ^ 3 ≡ (e + 1) * r.divisors.card
        [MOD (p ^ e * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact h1.of_dvd hdd
  have hfinal : p ^ (e - 2) * r ^ 3 ≡ (e + 1) * r.divisors.card [MOD (p ^ e).divisors.sum id] :=
    hk3mod.symm.trans hlast
  have hP1 : p ^ (e - 2) * r ^ 3 < (p ^ e).divisors.sum id := by
    have hpos : 0 < p ^ (e - 2) := pow_pos hp.pos _
    have h1 : p ^ (e - 2) * r ^ 3 < p ^ (e - 2) * p ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hsmall hpos
    have h2 : p ^ (e - 2) * p ^ 2 = p ^ e := by
      rw [← pow_add]; congr 1; omega
    omega
  have hTlt : (e + 1) * r.divisors.card < (p ^ e).divisors.sum id := by omega
  have heq : p ^ (e - 2) * r ^ 3 = (e + 1) * r.divisors.card :=
    eq_of_modEq_of_lt hfinal hP1 hTlt
  -- contradiction
  have h3 : p ^ (e - 2) * r ^ 3 ≤ (e + 1) * r := by rw [heq]; exact hTbound
  have h4 : p ^ (e - 2) * r ^ 2 ≤ e + 1 := by
    have h5 : p ^ (e - 2) * r ^ 2 * r = p ^ (e - 2) * r ^ 3 := by ring
    have h6 : p ^ (e - 2) * r ^ 2 * r ≤ (e + 1) * r := by rw [h5]; exact h3
    exact Nat.le_of_mul_le_mul_right h6 hr0
  have h6 : r ^ (3 * (e - 2)) < p ^ (2 * (e - 2)) := by
    have h7 : (r ^ 3) ^ (e - 2) < (p ^ 2) ^ (e - 2) :=
      Nat.pow_lt_pow_left hsmall (by omega)
    have h8 : (r ^ 3) ^ (e - 2) = r ^ (3 * (e - 2)) := by rw [← pow_mul]
    have h9 : (p ^ 2) ^ (e - 2) = p ^ (2 * (e - 2)) := by rw [← pow_mul]
    rw [h8, h9] at h7
    exact h7
  have h7 : p ^ (2 * (e - 2)) = (p ^ (e - 2)) ^ 2 := by ring
  have h8 : r ^ (3 * (e - 2)) * r ^ 4 < (e + 1) ^ 2 := by
    rw [h7] at h6
    have h9 : r ^ (3 * (e - 2)) * r ^ 4 < (p ^ (e - 2)) ^ 2 * r ^ 4 :=
      Nat.mul_lt_mul_of_pos_right h6 (by positivity)
    have h10 : (p ^ (e - 2)) ^ 2 * r ^ 4 = (p ^ (e - 2) * r ^ 2) ^ 2 := by ring
    have h11 : (p ^ (e - 2) * r ^ 2) ^ 2 ≤ (e + 1) ^ 2 := Nat.pow_le_pow_left h4 2
    omega
  have h9 : r ^ (3 * (e - 2)) * r ^ 4 = r ^ (3 * e - 2) := by
    rw [← pow_add]; congr 1; omega
  have h10 : r ^ (3 * e - 2) < (e + 1) ^ 2 := by rw [← h9]; exact h8
  have h11 : (2 : ℕ) ^ (3 * e - 2) ≤ r ^ (3 * e - 2) := Nat.pow_le_pow_left hr _
  have h12 : (e + 1) ^ 2 ≤ (2 : ℕ) ^ (3 * e - 2) := by
    have h13 : ∀ k : ℕ, (3 + k + 1) ^ 2 ≤ 2 ^ (3 * (3 + k) - 2) := by
      intro k
      induction k with
      | zero => norm_num
      | succ n ih =>
          have e1 : 3 * (3 + (n + 1)) - 2 = (3 * (3 + n) - 2) + 3 := by omega
          rw [e1, pow_add]
          have e2 : 3 + (n + 1) + 1 = (3 + n + 1) + 1 := by omega
          rw [e2]
          nlinarith
    obtain ⟨k, rfl⟩ : ∃ k, e = 3 + k := ⟨e - 3, by omega⟩
    exact h13 k
  omega


set_option maxHeartbeats 2400000 in
/-- The large-prime window in full generality: if `k = p^e * r` is a solution with `p` prime,
`p ∤ r`, `r >= 2` and `e >= 2`, then necessarily `p^2 < r^3`.
This is conclusion (a) of the step `oeis-a323250.R1.H1`. -/
theorem large_prime_window_gen {p r e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hr : 2 ≤ r)
    (hcop : p.Coprime r)
    (hcong : (p ^ e * r) ^ 3 ≡ (p ^ e * r).divisors.card
      [MOD (p ^ e * r).divisors.sum id]) : p ^ 2 < r ^ 3 := by
  rcases lt_trichotomy (r ^ 3) (p ^ 2) with h1 | h1 | h1
  · rcases eq_or_lt_of_le he with he2 | he3
    · subst he2
      exact absurd hcong (large_prime_window_sq hp hr hcop h1)
    · exact absurd hcong (large_prime_window_e3 hp he3 hr hcop h1)
  · exact absurd h1.symm (prime_sq_not_cube hp)
  · exact h1


/-- `3(j+6)+4 <= 2 * 2^(j+6)`. -/
theorem two_pow_linear_aux : ∀ j : ℕ, 3 * (j + 6) + 4 ≤ 2 * 2 ^ (j + 6) := by
  intro j
  induction j with
  | zero => norm_num
  | succ n ih =>
      have e1 : 2 ^ (n + 1 + 6) = 2 * 2 ^ (n + 6) := by
        rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
        ring
      rw [e1]
      nlinarith

/-- `2 * 2^k >= 3k + 4` for `k >= 6`. -/
theorem two_pow_linear {k : ℕ} (hk : 6 ≤ k) : 3 * k + 4 ≤ 2 * 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  exact two_pow_linear_aux j

/-- If `2^k < k + t + 4` then `k < 2t + 4`. -/
theorem exp_small_imp {k t : ℕ} (h : 2 ^ k < k + t + 4) : k < 2 * t + 4 := by
  by_contra hc
  push_neg at hc
  have hk : 6 ≤ k := by
    by_contra hk6
    push_neg at hk6
    have ht0 : t = 0 := by omega
    subst ht0
    interval_cases k <;> norm_num at h
  have h1 : 3 * k + 4 ≤ 2 * 2 ^ k := two_pow_linear hk
  have h3 : 2 * 2 ^ k < 2 * (k + t + 4) := by omega
  have h2 : 2 * (k + t + 4) ≤ 3 * k + 4 := by omega
  omega



/-- From `2^(e-3) < (e+1) * 2^t` and `e >= 3` get `e < 3t + 7`. -/
theorem exp_bound_aux {e t : ℕ} (he : 3 ≤ e) (h : 2 ^ (e - 3) < (e + 1) * 2 ^ t) :
    e < 3 * t + 7 := by
  by_cases hle : t ≤ e - 3
  · have hpoweq : 2 ^ (e - 3) = 2 ^ (e - 3 - t) * 2 ^ t := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpoweq] at h
    have h1 : 2 ^ (e - 3 - t) < e + 1 := Nat.lt_of_mul_lt_mul_right h
    have heq : (e - 3 - t) + t + 4 = e + 1 := by omega
    have h2 : 2 ^ (e - 3 - t) < (e - 3 - t) + t + 4 := by omega
    have h3 : e - 3 - t < 2 * t + 4 := exp_small_imp h2
    omega
  · push_neg at hle
    omega

set_option maxHeartbeats 2400000 in
/-- The exponent bound (conclusion (b) of the step R1.H1): if `k = p^e * r` is a solution,
`e >= 2`, `r >= 2` and `p ∤ r`, then `e < 3t + 7` whenever `r <= 2^t`. -/
theorem exponent_bound {p e r : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hr : 2 ≤ r)
    (hrp : ¬ p ∣ r)
    (hcong : (p ^ e * r) ^ 3 ≡ (p ^ e * r).divisors.card
      [MOD (p ^ e * r).divisors.sum id]) :
    ∀ t : ℕ, r ≤ 2 ^ t → e < 3 * t + 7 := by
  intro t hrt
  have he1 : 1 ≤ e := by omega
  have hcp : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hrp
  have hcop' : (p ^ e).Coprime r := by
    simpa using hcp.pow e 1
  have hσk : (p ^ e * r).divisors.sum id = (p ^ e).divisors.sum id * r.divisors.sum id :=
    sigma_mul_coprime hcop'
  have hτk : (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
    rw [card_mul_coprime hcop', card_pow_gen p e hp]
  have hdd : (p ^ e).divisors.sum id ∣ (p ^ e * r).divisors.sum id := by
    rw [hσk]
    exact dvd_mul_right _ _
  have hlast : (p ^ e * r) ^ 3 ≡ (e + 1) * r.divisors.card [MOD (p ^ e).divisors.sum id] := by
    have h1 : (p ^ e * r) ^ 3 ≡ (e + 1) * r.divisors.card
        [MOD (p ^ e * r).divisors.sum id] := by
      rw [hτk] at hcong
      exact hcong
    exact h1.of_dvd hdd
  have h1mod : p ^ (e + 1) ≡ 1 [MOD (p ^ e).divisors.sum id] := by
    have hd : (p ^ e).divisors.sum id ∣ p ^ (e + 1) - 1 := sigma_dvd_gen p e hp
    have hp1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ p hp.pos
    have hσgt := pow_lt_sigma_gen p e hp he1
    have h2 : 1 ≤ p ^ e := Nat.one_le_pow _ p hp.pos
    exact modEq_one_of_dvd hd hp1 (by omega)
  have hpow : p ^ (3 * e) ≡ p ^ (e - 2) [MOD (p ^ e).divisors.sum id] := by
    have h2 := h1mod.pow 2
    have e1 : (p ^ (e + 1)) ^ 2 = p ^ (2 * e + 2) := by
      rw [← pow_mul]; congr 1; ring
    rw [e1, show (1 : ℕ) ^ 2 = 1 by norm_num] at h2
    have h3 := h2.mul_right (p ^ (e - 2))
    have e2 : p ^ (2 * e + 2) * p ^ (e - 2) = p ^ (3 * e) := by
      rw [← pow_add]; congr 1; omega
    rwa [e2, one_mul] at h3
  have hk3mod : (p ^ e * r) ^ 3 ≡ p ^ (e - 2) * r ^ 3 [MOD (p ^ e).divisors.sum id] := by
    rw [show (p ^ e * r) ^ 3 = p ^ (3 * e) * r ^ 3 by ring]
    exact hpow.mul_right (r ^ 3)
  have hred : p ^ (e - 2) * r ^ 3 ≡ (e + 1) * r.divisors.card [MOD (p ^ e).divisors.sum id] :=
    hk3mod.symm.trans hlast
  have hmain : r ^ 3 ≡ (e + 1) * r.divisors.card * p ^ 3 [MOD (p ^ e).divisors.sum id] := by
    have h2 := hred.mul_right (p ^ 3)
    have e1 : p ^ (e - 2) * r ^ 3 * p ^ 3 = p ^ (e + 1) * r ^ 3 := by
      rw [show p ^ (e - 2) * r ^ 3 * p ^ 3 = p ^ (e - 2) * p ^ 3 * r ^ 3 by ring]
      rw [← pow_add]
      congr 2
      omega
    rw [e1] at h2
    have h3 : p ^ (e + 1) * r ^ 3 ≡ r ^ 3 [MOD (p ^ e).divisors.sum id] := by
      have h4 := h1mod.mul_right (r ^ 3)
      simpa using h4
    exact h3.symm.trans h2
  have hnp : ¬ (p ^ 3 ∣ r ^ 3) := by
    intro hx
    have h1 : p ∣ r ^ 3 := dvd_trans (dvd_pow_self p (by norm_num : 3 ≠ 0)) hx
    exact hrp (hp.dvd_of_dvd_pow h1)
  have hσgt := pow_lt_sigma_gen p e hp he1
  by_cases hle : (e + 1) * r.divisors.card * p ^ 3 ≤ r ^ 3
  · have hdvd : (p ^ e).divisors.sum id ∣ r ^ 3 - (e + 1) * r.divisors.card * p ^ 3 :=
      dvd_of_modEq_of_le hmain hle
    have hpos : r ^ 3 - (e + 1) * r.divisors.card * p ^ 3 ≠ 0 := by
      intro hz
      have heq : r ^ 3 = (e + 1) * r.divisors.card * p ^ 3 := by omega
      exact hnp (by rw [heq]; exact dvd_mul_left _ _)
    have hge : (p ^ e).divisors.sum id ≤ r ^ 3 - (e + 1) * r.divisors.card * p ^ 3 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd
    have hpe : p ^ e < r ^ 3 := by omega
    have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    have h2 : r ^ 3 ≤ (2 ^ t) ^ 3 := Nat.pow_le_pow_left hrt 3
    have h3 : ((2 : ℕ) ^ t) ^ 3 = 2 ^ (3 * t) := by
      rw [← pow_mul]; congr 1; ring
    have h4 : 2 ^ e < 2 ^ (3 * t) := by omega
    have h5 : e < 3 * t := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h4
    omega
  · push_neg at hle
    have hdvd : (p ^ e).divisors.sum id ∣ (e + 1) * r.divisors.card * p ^ 3 - r ^ 3 :=
      dvd_of_modEq_of_le hmain.symm (le_of_lt hle)
    have hpos : (e + 1) * r.divisors.card * p ^ 3 - r ^ 3 ≠ 0 := by
      intro hz
      have heq : r ^ 3 = (e + 1) * r.divisors.card * p ^ 3 := by omega
      exact hnp (by rw [heq]; exact dvd_mul_left _ _)
    have hge : (p ^ e).divisors.sum id ≤ (e + 1) * r.divisors.card * p ^ 3 - r ^ 3 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd
    have hpe : p ^ e < (e + 1) * r.divisors.card * p ^ 3 := by omega
    rcases eq_or_lt_of_le he with he2 | he3
    · subst he2
      omega
    · have h1 : p ^ (e - 3) * p ^ 3 = p ^ e := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : p ^ (e - 3) < (e + 1) * r.divisors.card := by
        have h3 : p ^ (e - 3) * p ^ 3 < ((e + 1) * r.divisors.card) * p ^ 3 := by
          calc p ^ (e - 3) * p ^ 3 = p ^ e := h1
            _ < (e + 1) * r.divisors.card * p ^ 3 := hpe
        exact Nat.lt_of_mul_lt_mul_right h3
      have h5 : (e + 1) * r.divisors.card ≤ (e + 1) * r :=
        Nat.mul_le_mul_left _ (Nat.card_divisors_le_self r)
      have h6 : (e + 1) * r ≤ (e + 1) * 2 ^ t := Nat.mul_le_mul_left _ hrt
      have h7 : 2 ^ (e - 3) ≤ p ^ (e - 3) := Nat.pow_le_pow_left hp.two_le _
      have h8 : 2 ^ (e - 3) < (e + 1) * 2 ^ t := by omega
      exact exp_bound_aux (by omega) h8

end A323250

namespace OMA.A323250R1H1

theorem main : OMA.R_oeis_a323250_R1.H1 := by
  intro p e r hp he2 hr2 hrp hcong
  have hcp : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hrp
  exact ⟨A323250.large_prime_window_gen hp he2 hr2 hcp hcong,
         A323250.exponent_bound hp he2 hr2 hrp hcong,
         OMA.R_oeis_a323250_R1.local_reduced hp he2 hrp hcong⟩

end OMA.A323250R1H1

theorem OMA.solution : OMA.R_oeis_a323250_R1.H1 := OMA.A323250R1H1.main