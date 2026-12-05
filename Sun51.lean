/-
Sun, arXiv:2405.03626v8, Conjecture 5.1 (ii) and (iii), for the determinant
`{3,2}_n = det [ ((j^2 + 3 j k + 2 k^2) / n) ]_{2 ≤ j,k ≤ n-2}` (Jacobi symbols):

* `Sun51.sun_conj_5_1_ii`  : if `n ≡ 3 (mod 4)` then `φ(n)/2` divides `{3,2}_n`;
* `Sun51.sun_conj_5_1_iii` : if `n ≡ 3 (mod 8)` then `{3,2}_n = (φ(n)/2) x^2` for some integer `x`.

No hypotheses beyond Mathlib.  Paper proof: `proof.md` in the parent directory.  The Lean route avoids
eigenvalues and cyclotomic fields (see `lean/tasks/` for the plan of each part):
  WPA  composite `n`: the determinant vanishes;
  WPB  prime `p ≥ 7`: reduction to two circulant minors `cmin m fp * cmin m fm`;
  WPC  the minor of a zero-sum circulant is invariant under translating the kernel;
  WPD  a skew-symmetric integer matrix has square determinant;
  WPE  even zero-sum kernel: the minor is `m` times a square.
-/
import Mathlib

namespace Sun51

/-- Sun's determinant `{c,d}_n = det [ ((j^2 + c j k + d k^2) / n) ]_{2 ≤ j,k ≤ n-2}`
(Jacobi symbol entries). For `n = 3` the index set is empty and the value is `1`. -/
def sunDet (c d : ℤ) (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun (j k : ↥(Finset.Icc 2 (n - 2))) =>
    jacobiSym (((j : ℕ) : ℤ) ^ 2 + c * ((j : ℕ) : ℤ) * ((k : ℕ) : ℤ) + d * ((k : ℕ) : ℤ) ^ 2) n)

/-- The principal minor of the circulant matrix `[c (i - j)]` on `ZMod m`,
obtained by deleting the row and the column with index `0`. -/
def cmin (m : ℕ) [NeZero m] (c : ZMod m → ℤ) : ℤ :=
  Matrix.det (Matrix.of fun (i j : {k : ZMod m // k ≠ 0}) => c ((i : ZMod m) - (j : ZMod m)))

/-! ## WPA -/

section WPA_part

open Matrix Finset

namespace WPA

/-- Every `n ≡ 3 (mod 4)` has a prime factor `ℓ ≡ 3 (mod 4)`. -/
theorem exists_prime_three_mod_four (n : ℕ) (hn : n % 4 = 3) :
    ∃ ℓ, ℓ.Prime ∧ ℓ % 4 = 3 ∧ ℓ ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hn1 : n ≠ 1 := by omega
  have hp := Nat.minFac_prime hn1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hp2 : n.minFac % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exfalso; rw [h] at hm; omega
    · exact h
  rcases (show n.minFac % 4 = 1 ∨ n.minFac % 4 = 3 by omega) with h1 | h3
  · have hm4 : m % 4 = 3 := by
      have := Nat.mul_mod n.minFac m 4
      rw [← hm, hn, h1, one_mul, Nat.mod_mod] at this
      exact this.symm
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
    have hmn : m < n := by
      have := hp.two_le
      have : 0 < m := Nat.pos_of_ne_zero hm0
      rw [hm]; nlinarith
    obtain ⟨ℓ, h1', h2', h3'⟩ := ih m hmn hm4
    exact ⟨ℓ, h1', h2', h3'.trans ⟨n.minFac, hm.trans (mul_comm _ _)⟩⟩
  · exact ⟨n.minFac, hp, h3, ⟨m, hm⟩⟩

/-- The Jacobi symbol `J(a | b)` only depends on `a` modulo `b`. -/
theorem jac_congr {a a' : ℤ} {b : ℕ} (h : a ≡ a' [ZMOD b]) : jacobiSym a b = jacobiSym a' b :=
  jacobiSym.mod_left' h

/-- `J(a | ℓ d)` only depends on `a` modulo `d` when `ℓ ∣ d`. -/
theorem jac_congr_sq (ℓ d : ℕ) [NeZero ℓ] [NeZero d] (hdvd : ℓ ∣ d) {a b : ℤ}
    (h : a ≡ b [ZMOD d]) : jacobiSym a (ℓ * d) = jacobiSym b (ℓ * d) := by
  rw [jacobiSym.mul_right, jacobiSym.mul_right, jac_congr h,
    jac_congr (h.of_dvd (Int.natCast_dvd_natCast.mpr hdvd))]

/-- Sum of `χ((j+x)(j+2x)x)` over `ZMod ℓ` vanishes for `ℓ ≡ 3 (mod 4)`. -/
theorem char_sum_zero (ℓ : ℕ) [Fact ℓ.Prime] (h4 : ℓ % 4 = 3) (j : ZMod ℓ) :
    ∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) ((j + x) * (j + 2 * x) * x) = 0 := by
  have hneg : quadraticChar (ZMod ℓ) (-1) = -1 := by
    have h := jacobiSym.at_neg_one (b := ℓ) (Nat.odd_iff.mpr (by omega))
    rw [ZMod.χ₄_nat_three_mod_four h4, ← jacobiSym.legendreSym.to_jacobiSym] at h
    simpa [legendreSym] using h
  have key : ∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) ((j + x) * (j + 2 * x) * x) =
      ∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) ((j + (-j - x)) * (j + 2 * (-j - x)) * (-j - x)) :=
    (Fintype.sum_bijective (fun x : ZMod ℓ => -j - x) (Equiv.subLeft (-j)).bijective _ _
      (fun x => rfl)).symm
  have key2 : ∀ x : ZMod ℓ,
      quadraticChar (ZMod ℓ) ((j + (-j - x)) * (j + 2 * (-j - x)) * (-j - x)) =
      - quadraticChar (ZMod ℓ) ((j + x) * (j + 2 * x) * x) := by
    intro x
    have : (j + (-j - x)) * (j + 2 * (-j - x)) * (-j - x) =
        (-1) * ((j + x) * (j + 2 * x) * x) := by ring
    rw [this, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => key2 x), Finset.sum_neg_distrib] at key
  linarith

/-- A sum over `i < ℓ` is a sum over `ZMod ℓ`. -/
theorem sum_range_zmod (ℓ : ℕ) [NeZero ℓ] (G : ZMod ℓ → ℤ) :
    ∑ i ∈ Finset.range ℓ, G (i : ZMod ℓ) = ∑ x : ZMod ℓ, G x := by
  refine Finset.sum_nbij' (fun i => (i : ZMod ℓ)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl

/-- The sum over `i < ℓ` of the Legendre-symbol terms vanishes. -/
theorem range_sum_zero (ℓ d : ℕ) [Fact ℓ.Prime] (h4 : ℓ % 4 = 3) (hd : ¬ ℓ ∣ d) (j : ℤ) :
    ∑ i ∈ Finset.range ℓ,
      jacobiSym ((j + d * i) * (j + 2 * (d * i))) ℓ * jacobiSym ((d : ℤ) * i) ℓ = 0 := by
  have hD : (d : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hd
  set F : ZMod ℓ → ℤ := fun x =>
    quadraticChar (ZMod ℓ) (((j : ZMod ℓ) + x) * ((j : ZMod ℓ) + 2 * x) * x) with hF
  have hterm : ∀ i : ℕ, jacobiSym ((j + d * i) * (j + 2 * (d * i))) ℓ *
      jacobiSym ((d : ℤ) * i) ℓ = F ((d : ZMod ℓ) * (i : ZMod ℓ)) := by
    intro i
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym, ← legendreSym.mul]
    simp only [legendreSym, hF]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    sum_range_zmod ℓ (fun x => F ((d : ZMod ℓ) * x))]
  rw [Fintype.sum_bijective _ (mulLeft_bijective₀ (d : ZMod ℓ) hD) _ F (fun x => rfl)]
  exact char_sum_zero ℓ h4 (j : ZMod ℓ)

/-- Case 1: `ℓ² ∣ n`: two equal rows. -/
theorem case_sq (ℓ d : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hd3 : 3 ≤ d) (hdvd : ℓ ∣ d) :
    sunDet 3 2 (ℓ * d) = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero d := ⟨by omega⟩
  have hn : 3 * d ≤ ℓ * d := Nat.mul_le_mul_right d hℓ3
  have h1 : 2 ∈ Finset.Icc 2 (ℓ * d - 2) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have h2 : 2 + d ∈ Finset.Icc 2 (ℓ * d - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  unfold sunDet
  refine Matrix.det_zero_of_row_eq (i := ⟨2, h1⟩) (j := ⟨2 + d, h2⟩) ?_ ?_
  · intro h
    have := congrArg Subtype.val h
    simp only at this
    omega
  · funext k
    simp only [Matrix.of_apply]
    show jacobiSym (((2 : ℕ) : ℤ) ^ 2 + 3 * ((2 : ℕ) : ℤ) * ((k : ℕ) : ℤ) +
        2 * ((k : ℕ) : ℤ) ^ 2) (ℓ * d) =
      jacobiSym (((2 + d : ℕ) : ℤ) ^ 2 + 3 * ((2 + d : ℕ) : ℤ) * ((k : ℕ) : ℤ) +
        2 * ((k : ℕ) : ℤ) ^ 2) (ℓ * d)
    apply jac_congr_sq ℓ d hdvd
    rw [Int.modEq_iff_dvd]
    exact ⟨4 + d + 3 * ((k : ℕ) : ℤ), by push_cast; ring⟩

/-- The kernel identity: row `j` against the vector `v`. -/
theorem kernel_sum (ℓ d : ℕ) [Fact ℓ.Prime] (h4 : ℓ % 4 = 3) (hd3 : 3 ≤ d)
    (hdvd : ¬ ℓ ∣ d) (j : ℕ) :
    ∑ k ∈ Finset.Icc 2 (ℓ * d - 2),
      jacobiSym ((j : ℤ) ^ 2 + 3 * (j : ℤ) * (k : ℤ) + 2 * (k : ℤ) ^ 2) (ℓ * d) *
        (if d ∣ k then jacobiSym (k : ℤ) ℓ else 0) = 0 := by
  have hℓp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓp.ne_zero⟩
  have : NeZero d := ⟨by omega⟩
  have hℓ3 : 3 ≤ ℓ := by have := hℓp.two_le; omega
  have hn : 3 * d ≤ ℓ * d := Nat.mul_le_mul_right d hℓ3
  set T : ℕ → ℤ := fun k =>
    jacobiSym ((j : ℤ) ^ 2 + 3 * (j : ℤ) * (k : ℤ) + 2 * (k : ℤ) ^ 2) (ℓ * d) *
      (if d ∣ k then jacobiSym (k : ℤ) ℓ else 0) with hT
  show ∑ k ∈ Finset.Icc 2 (ℓ * d - 2), T k = 0
  -- Step A: extend to `range (ℓ d)`.
  have hA : ∑ k ∈ Finset.Icc 2 (ℓ * d - 2), T k = ∑ k ∈ Finset.range (ℓ * d), T k := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_range]; omega
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc] at hx'
      by_cases hx0 : x = 0
      · subst hx0
        simp [hT, jacobiSym.zero_left (show 1 < ℓ by omega)]
      · have hnd : ¬ d ∣ x := by
          intro hdx
          rcases (show x = 1 ∨ x = ℓ * d - 1 by omega) with h | h
          · subst h; have := Nat.le_of_dvd one_pos hdx; omega
          · have h' : d ∣ ℓ * d - x := Nat.dvd_sub (Dvd.intro_left ℓ rfl) hdx
            rw [show ℓ * d - x = 1 by omega] at h'
            have := Nat.le_of_dvd one_pos h'; omega
        simp [hT, hnd]
  -- Step B: only multiples of `d` contribute.
  have hB : ∑ k ∈ Finset.range (ℓ * d), T k = ∑ i ∈ Finset.range ℓ, T (d * i) := by
    rw [← Finset.sum_image (s := Finset.range ℓ) (g := fun i => d * i)
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    symm
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_range] at hi ⊢
      nlinarith
    · intro x hx hx'
      have hnd : ¬ d ∣ x := by
        rintro ⟨i, rfl⟩
        apply hx'
        rw [Finset.mem_image]
        refine ⟨i, ?_, rfl⟩
        rw [Finset.mem_range] at hx ⊢
        by_contra hi
        rw [not_lt] at hi
        have : d * ℓ ≤ d * i := Nat.mul_le_mul_left d hi
        nlinarith
      simp [hT, hnd]
  -- Step C: factor out `J(j² | d)`.
  have hC : ∀ i : ℕ, T (d * i) = jacobiSym ((j : ℤ) ^ 2) d *
      (jacobiSym (((j : ℤ) + d * i) * ((j : ℤ) + 2 * (d * i))) ℓ *
        jacobiSym ((d : ℤ) * i) ℓ) := by
    intro i
    simp only [hT, dvd_mul_right, if_true]
    rw [jacobiSym.mul_right]
    have hmod : (j : ℤ) ^ 2 + 3 * (j : ℤ) * ((d * i : ℕ) : ℤ) + 2 * ((d * i : ℕ) : ℤ) ^ 2 ≡
        (j : ℤ) ^ 2 [ZMOD d] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(3 * (j : ℤ) * i + 2 * d * i ^ 2), by push_cast; ring⟩
    rw [jac_congr hmod]
    have heq : (j : ℤ) ^ 2 + 3 * (j : ℤ) * ((d * i : ℕ) : ℤ) + 2 * ((d * i : ℕ) : ℤ) ^ 2 =
        ((j : ℤ) + d * i) * ((j : ℤ) + 2 * (d * i)) := by push_cast; ring
    rw [heq]
    push_cast
    ring
  rw [hA, hB, Finset.sum_congr rfl (fun i _ => hC i), ← Finset.mul_sum,
    range_sum_zero ℓ d h4 hdvd (j : ℤ), mul_zero]

/-- Case 2: `ℓ ∤ n/ℓ`: a nonzero kernel vector. -/
theorem case_coprime (ℓ d : ℕ) (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 3) (hd3 : 3 ≤ d)
    (hdvd : ¬ ℓ ∣ d) : sunDet 3 2 (ℓ * d) = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hn : 3 * d ≤ ℓ * d := Nat.mul_le_mul_right d hℓ3
  have hdmem : d ∈ Finset.Icc 2 (ℓ * d - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  unfold sunDet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun k => if d ∣ (k : ℕ) then jacobiSym ((k : ℕ) : ℤ) ℓ else 0, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨d, hdmem⟩
    simp only [dvd_refl, if_true, Pi.zero_apply] at this
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff] at this
    apply hdvd
    exact (ZMod.natCast_eq_zero_iff d ℓ).mp (by exact_mod_cast this)
  · funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have := kernel_sum ℓ d h4 hd3 hdvd (j : ℕ)
    rw [← Finset.sum_coe_sort] at this
    simpa using this

end WPA

theorem sunDet_composite (n : ℕ) (hn : n % 4 = 3) (hc : ¬ n.Prime) : sunDet 3 2 n = 0 := by
  obtain ⟨ℓ, hℓ, h4, ⟨d, rfl⟩⟩ := WPA.exists_prime_three_mod_four n hn
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hd1 : d ≠ 1 := by rintro rfl; simp [hℓ] at hc
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn
  have hdodd : d % 2 = 1 := by
    rcases Nat.even_or_odd d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exfalso; have : (ℓ * (e + e)) % 4 = (2 * (ℓ * e)) % 4 := by ring_nf
      omega
    · omega
  have hd3 : 3 ≤ d := by omega
  by_cases hdvd : ℓ ∣ d
  · exact WPA.case_sq ℓ d hℓ hℓ3 hd3 hdvd
  · exact WPA.case_coprime ℓ d hℓ h4 hd3 hdvd

end WPA_part

/-! ## WPB -/

section WPB_part

open Matrix Finset

namespace WPB

/-- `det [P Q; Q P] = det (P + Q) * det (P - Q)`. -/
theorem det_fromBlocks_symm {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) :
    (Matrix.fromBlocks P Q Q P).det = (P + Q).det * (P - Q).det := by
  have h : Matrix.fromBlocks (1 : Matrix n n R) 1 0 1 * Matrix.fromBlocks P Q Q P *
      Matrix.fromBlocks (1 : Matrix n n R) (-1) 0 1 = Matrix.fromBlocks (P + Q) 0 Q (P - Q) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp only [one_mul, mul_one, mul_neg]
      abel
    · simp
    · simp only [zero_mul, one_mul, mul_one, mul_neg, zero_add]
      abel
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂] at h2
  simpa using h2

/-- `f x = χ ((x + 1) (x + 2))`, with `χ` the quadratic character modulo `p`. -/
def f (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ :=
  quadraticChar (ZMod p) ((x + 1) * (x + 2))

section

variable {p : ℕ} [Fact p.Prime]

theorem chi_sq {y : ZMod p} (hy : y ≠ 0) : quadraticChar (ZMod p) (y ^ 2) = 1 := by
  rw [map_pow]
  exact quadraticChar_sq_one hy

theorem ne_zero_of_chi {y : ZMod p} (hy : quadraticChar (ZMod p) y = 1) : y ≠ 0 := by
  rintro rfl
  rw [MulChar.map_zero] at hy
  exact zero_ne_one hy

theorem jac_entry (j k : ℕ) :
    jacobiSym ((j : ℤ) ^ 2 + 3 * (j : ℤ) * (k : ℤ) + 2 * (k : ℤ) ^ 2) p =
      quadraticChar (ZMod p) (((j : ZMod p) + k) * ((j : ZMod p) + 2 * k)) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  congr 1
  push_cast
  ring

theorem chi_entry (x y : ZMod p) (hy : y ≠ 0) :
    quadraticChar (ZMod p) ((x + y) * (x + 2 * y)) = f p (x / y) := by
  unfold f
  have h : (x + y) * (x + 2 * y) = y ^ 2 * ((x / y + 1) * (x / y + 2)) := by
    field_simp
  rw [h, map_mul, chi_sq hy, one_mul]

theorem f_two_div (x : ZMod p) (hx : x ≠ 0) :
    f p (2 / x) = quadraticChar (ZMod p) 2 * f p x := by
  unfold f
  have h : (2 / x + 1) * (2 / x + 2) = (x⁻¹) ^ 2 * (2 * ((x + 1) * (x + 2))) := by
    field_simp
    ring
  rw [h, map_mul, chi_sq (inv_ne_zero hx), one_mul, map_mul]

theorem f_neg_two_div (x : ZMod p) (hx : x ≠ 0) :
    f p (-2 / x) = quadraticChar (ZMod p) 2 * f p (-x) := by
  have h := f_two_div (-x) (neg_ne_zero.2 hx)
  rwa [div_neg, ← neg_div] at h

theorem chi_neg_one (h4 : p % 4 = 3) : quadraticChar (ZMod p) (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]
  simp [h4]

theorem cubic_sum_zero (h4 : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x * f p x = 0 := by
  have hneg := chi_neg_one (p := p) h4
  have key : ∀ x : ZMod p, quadraticChar (ZMod p) (-2 - x) * f p (-2 - x) =
      -(quadraticChar (ZMod p) x * f p x) := by
    intro x
    unfold f
    rw [← map_mul, ← map_mul]
    have h : (-2 - x) * ((-2 - x + 1) * (-2 - x + 2)) = (-1) * (x * ((x + 1) * (x + 2))) := by
      ring
    rw [h, map_mul, hneg]
    ring
  have h := Equiv.sum_comp (Equiv.subLeft (-2 : ZMod p))
    (fun x => quadraticChar (ZMod p) x * f p x)
  simp only [Equiv.subLeft_apply, key, Finset.sum_neg_distrib] at h
  linarith

/-- A parametrisation of the nonzero squares modulo `p = 2 m + 1` by `ZMod m`. -/
theorem exists_pw (m : ℕ) [NeZero m] (hpm : p = 2 * m + 1) :
    ∃ pw : ZMod m → ZMod p, pw 0 = 1 ∧ (∀ i j, pw (i + j) = pw i * pw j) ∧
      Function.Injective pw ∧ ∀ i, quadraticChar (ZMod p) (pw i) = 1 := by
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf r = 2 * m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hr, Nat.card_eq_fintype_card, ZMod.card_units p]
    omega
  have hord2 : orderOf (r ^ 2) = m := by
    rw [orderOf_pow' r (by norm_num), hord, Nat.gcd_eq_right (dvd_mul_right 2 m),
      Nat.mul_div_cancel_left m (by norm_num)]
  have hγm : ((r : ZMod p) ^ 2) ^ m = 1 := by
    have h := pow_orderOf_eq_one (r ^ 2)
    rw [hord2] at h
    have h' := congrArg Units.val h
    simpa using h'
  refine ⟨fun i => ((r : ZMod p) ^ 2) ^ i.val, by simp, ?_, ?_, ?_⟩
  · intro i j
    show ((r : ZMod p) ^ 2) ^ (i + j).val = ((r : ZMod p) ^ 2) ^ i.val * ((r : ZMod p) ^ 2) ^ j.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hγm).symm
  · intro i j h
    have h' : (r ^ 2) ^ i.val = (r ^ 2) ^ j.val := by
      apply Units.ext
      simpa using h
    rw [pow_eq_pow_iff_modEq, hord2] at h'
    exact ZMod.val_injective m (Nat.ModEq.eq_of_lt_of_lt h' (ZMod.val_lt i) (ZMod.val_lt j))
  · intro i
    show quadraticChar (ZMod p) (((r : ZMod p) ^ 2) ^ i.val) = 1
    have h : ((r : ZMod p) ^ 2) ^ i.val = ((r : ZMod p) ^ i.val) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h]
    exact chi_sq (pow_ne_zero _ r.ne_zero)

/-- The nonzero residues are exactly `± pw i`. -/
theorem image_union (m : ℕ) [NeZero m] (hpm : p = 2 * m + 1)
    (hneg : quadraticChar (ZMod p) (-1) = -1)
    (pw : ZMod m → ZMod p) (hpwinj : Function.Injective pw)
    (hpwchi : ∀ i, quadraticChar (ZMod p) (pw i) = 1) :
    Disjoint (Finset.univ.image pw) (Finset.univ.image fun i => -pw i) ∧
    (Finset.univ.image pw) ∪ (Finset.univ.image fun i => -pw i) =
      Finset.univ.erase (0 : ZMod p) := by
  have hpwne : ∀ i, pw i ≠ 0 := by
    intro i
    exact ne_zero_of_chi (hpwchi i)
  have hchineg : ∀ i, quadraticChar (ZMod p) (-pw i) = -1 := by
    intro i
    rw [← neg_one_mul, map_mul, hneg, hpwchi, mul_one]
  have hdisj : Disjoint (Finset.univ.image pw) (Finset.univ.image fun i => -pw i) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, hj⟩ := hx'
    have h1 := hchineg j
    rw [hj, hpwchi] at h1
    omega
  have hinj : Function.Injective (fun i => -pw i) := fun a b h => hpwinj (neg_injective h)
  refine ⟨hdisj, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases hx with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact hpwne i
    · exact neg_ne_zero.2 (hpwne i)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpwinj,
      Finset.card_image_of_injective _ hinj,
      Finset.card_univ, ZMod.card]
    omega

/-- The reindexing: `{3,2}_p` is a product of two circulant minors. -/
theorem det_reduction (m : ℕ) [NeZero m] (hpm : p = 2 * m + 1)
    (hneg : quadraticChar (ZMod p) (-1) = -1)
    (pw : ZMod m → ZMod p) (hpw0 : pw 0 = 1) (hpwsub : ∀ i j, pw (i - j) = pw i / pw j)
    (hpwinj : Function.Injective pw) (hpwchi : ∀ i, quadraticChar (ZMod p) (pw i) = 1) :
    sunDet 3 2 p = cmin m (fun i => f p (pw i) + f p (-pw i)) *
      cmin m (fun i => f p (pw i) - f p (-pw i)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpwne : ∀ i, pw i ≠ 0 := by
    intro i
    exact ne_zero_of_chi (hpwchi i)
  have hchineg : ∀ i, quadraticChar (ZMod p) (-pw i) = -1 := by
    intro i
    rw [← neg_one_mul, map_mul, hneg, hpwchi, mul_one]
  have hne11 : ∀ i j, pw i ≠ -pw j := by
    intro i j h
    have h1 := hchineg j
    rw [← h, hpwchi] at h1
    omega
  let ev : {k : ZMod m // k ≠ 0} ⊕ {k : ZMod m // k ≠ 0} → ZMod p :=
    Sum.elim (fun i => pw i) (fun i => -pw i)
  have hev0 : ∀ s, ev s ≠ 0 := by
    rintro (i | i)
    · exact hpwne i
    · exact neg_ne_zero.2 (hpwne i)
  have hev1 : ∀ s, ev s ≠ 1 := by
    rintro (i | i) h
    · exact i.2 (hpwinj (h.trans hpw0.symm))
    · have h' : pw 0 = -pw i := by rw [hpw0]; exact h.symm
      exact hne11 _ _ h'
  have hevm1 : ∀ s, ev s ≠ -1 := by
    rintro (i | i) h
    · have h' : pw i = -pw 0 := by rw [hpw0]; exact h
      exact hne11 _ _ h'
    · have h' : pw i = pw 0 := by rw [hpw0]; exact neg_injective h
      exact i.2 (hpwinj h')
  have hevinj : Function.Injective ev := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext (hpwinj h))
    · exact absurd h (hne11 _ _)
    · exact absurd h.symm (hne11 _ _)
    · exact congrArg Sum.inr (Subtype.ext (hpwinj (neg_injective h)))
  have hval : ∀ s, (ev s).val ∈ Finset.Icc 2 (p - 2) := by
    intro s
    have h0 : (ev s).val ≠ 0 := by
      intro h
      exact hev0 s ((ZMod.val_eq_zero _).1 h)
    have h1 : (ev s).val ≠ 1 := by
      intro h
      apply hev1 s
      rw [← ZMod.natCast_zmod_val (ev s), h, Nat.cast_one]
    have h2 : (ev s).val ≠ p - 1 := by
      intro h
      apply hevm1 s
      rw [← ZMod.natCast_zmod_val (ev s), h, Nat.cast_sub (by omega), ZMod.natCast_self,
        Nat.cast_one, zero_sub]
    have h3 := ZMod.val_lt (ev s)
    rw [Finset.mem_Icc]
    omega
  let g : {k : ZMod m // k ≠ 0} ⊕ {k : ZMod m // k ≠ 0} → ↥(Finset.Icc 2 (p - 2)) :=
    fun s => ⟨(ev s).val, hval s⟩
  have hginj : Function.Injective g := by
    intro s s' h
    exact hevinj (ZMod.val_injective p (Subtype.ext_iff.mp h))
  have hcard0 : Fintype.card {k : ZMod m // k ≠ 0} = m - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
  have hcard : Fintype.card ({k : ZMod m // k ≠ 0} ⊕ {k : ZMod m // k ≠ 0}) =
      Fintype.card ↥(Finset.Icc 2 (p - 2)) := by
    rw [Fintype.card_sum, hcard0, Fintype.card_coe, Nat.card_Icc]
    omega
  let ge : {k : ZMod m // k ≠ 0} ⊕ {k : ZMod m // k ≠ 0} ≃ ↥(Finset.Icc 2 (p - 2)) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hcard⟩)
  have hgcast : ∀ s, (((ge s : ↥(Finset.Icc 2 (p - 2))) : ℕ) : ZMod p) = ev s :=
    fun s => ZMod.natCast_zmod_val (ev s)
  have hentry : ∀ s s',
      jacobiSym ((((ge s : ↥(Finset.Icc 2 (p - 2))) : ℕ) : ℤ) ^ 2 +
        3 * (((ge s : ↥(Finset.Icc 2 (p - 2))) : ℕ) : ℤ) *
          (((ge s' : ↥(Finset.Icc 2 (p - 2))) : ℕ) : ℤ) +
        2 * (((ge s' : ↥(Finset.Icc 2 (p - 2))) : ℕ) : ℤ) ^ 2) p = f p (ev s / ev s') := by
    intro s s'
    rw [jac_entry, hgcast, hgcast, chi_entry _ _ (hev0 s')]
  let P : Matrix {k : ZMod m // k ≠ 0} {k : ZMod m // k ≠ 0} ℤ :=
    Matrix.of fun i j => f p (pw ((i : ZMod m) - (j : ZMod m)))
  let Q : Matrix {k : ZMod m // k ≠ 0} {k : ZMod m // k ≠ 0} ℤ :=
    Matrix.of fun i j => f p (-pw ((i : ZMod m) - (j : ZMod m)))
  have hsub : (Matrix.of fun (j k : ↥(Finset.Icc 2 (p - 2))) =>
      jacobiSym (((j : ℕ) : ℤ) ^ 2 + 3 * ((j : ℕ) : ℤ) * ((k : ℕ) : ℤ) + 2 * ((k : ℕ) : ℤ) ^ 2)
        p).submatrix ge ge = Matrix.fromBlocks P Q Q P := by
    ext s s'
    rw [Matrix.submatrix_apply, Matrix.of_apply, hentry]
    rcases s with i | i <;> rcases s' with j | j
    · simp [ev, P, hpwsub]
    · simp [ev, Q, hpwsub, div_neg]
    · simp [ev, Q, hpwsub, neg_div]
    · simp [ev, P, hpwsub]
  have hPQ1 : P + Q = Matrix.of fun (i j : {k : ZMod m // k ≠ 0}) =>
      (fun i => f p (pw i) + f p (-pw i)) ((i : ZMod m) - (j : ZMod m)) := by
    ext i j
    rfl
  have hPQ2 : P - Q = Matrix.of fun (i j : {k : ZMod m // k ≠ 0}) =>
      (fun i => f p (pw i) - f p (-pw i)) ((i : ZMod m) - (j : ZMod m)) := by
    ext i j
    rfl
  unfold sunDet cmin
  rw [← Matrix.det_submatrix_equiv_self ge, hsub, det_fromBlocks_symm, hPQ1, hPQ2]

theorem main (m : ℕ) [NeZero m] (hpm : p = 2 * m + 1) (h4 : p % 4 = 3) (h7 : 7 ≤ p) :
    ∃ (fp fm : ZMod m → ℤ) (t : ZMod m),
      sunDet 3 2 p = cmin m fp * cmin m fm ∧
      (∑ k, fm k = 0) ∧
      (∀ k, fm (t - k) = fm (t + k)) ∧
      (p % 8 = 3 → ∀ k, fp (t - k) = - fp (t + k)) := by
  classical
  have hneg := chi_neg_one (p := p) h4
  obtain ⟨pw, hpw0, hpwadd, hpwinj, hpwchi⟩ := exists_pw (p := p) m hpm
  have hpwne : ∀ i, pw i ≠ 0 := by
    intro i
    exact ne_zero_of_chi (hpwchi i)
  have hpwsub : ∀ i j, pw (i - j) = pw i / pw j := by
    intro i j
    rw [eq_div_iff (hpwne j), ← hpwadd, sub_add_cancel]
  have hchineg : ∀ i, quadraticChar (ZMod p) (-pw i) = -1 := by
    intro i
    rw [← neg_one_mul, map_mul, hneg, hpwchi, mul_one]
  obtain ⟨hdisj, himg⟩ := image_union (p := p) m hpm hneg pw hpwinj hpwchi
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  -- the sum of `fm`
  have hsum : ∑ k : ZMod m, (f p (pw k) - f p (-pw k)) = 0 := by
    have h0 := cubic_sum_zero (p := p) h4
    have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) x * f p x =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) x * f p x := by
      rw [Finset.sum_erase]
      rw [MulChar.map_zero, zero_mul]
    rw [h1, ← himg, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hpwinj h),
      Finset.sum_image (fun a _ b _ h => hpwinj (neg_injective h)), ← Finset.sum_add_distrib] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro k _
    rw [hpwchi, hchineg]
    ring
  -- the centre `t`
  have hc : ∃ c : ZMod p, c ≠ 0 ∧ quadraticChar (ZMod p) c = 1 ∧
      ((c = 2 ∧ quadraticChar (ZMod p) 2 = 1) ∨ (c = -2 ∧ quadraticChar (ZMod p) 2 = -1)) := by
    rcases quadraticChar_dichotomy h2ne with h | h
    · exact ⟨2, h2ne, h, Or.inl ⟨rfl, h⟩⟩
    · refine ⟨-2, neg_ne_zero.2 h2ne, ?_, Or.inr ⟨rfl, h⟩⟩
      rw [← neg_one_mul, map_mul, hneg, h]
      norm_num
  obtain ⟨c, hc0, hcchi, hcase⟩ := hc
  have hcmem : c ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.2 ⟨hc0, Finset.mem_univ _⟩
  rw [← himg, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hcmem
  have hu : ∃ u, pw u = c := by
    rcases hcmem with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
    · exact ⟨u, hu⟩
    · exfalso
      have h1 := hchineg u
      rw [hu, hcchi] at h1
      omega
  obtain ⟨u, hu⟩ := hu
  have hmodd : 2 * ((m + 1) / 2) = m + 1 := by omega
  have htt : u * (((m + 1) / 2 : ℕ) : ZMod m) + u * (((m + 1) / 2 : ℕ) : ZMod m) = u := by
    have h1 : ((2 * ((m + 1) / 2) : ℕ) : ZMod m) = 1 := by
      rw [hmodd, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    rw [← mul_add, ← two_mul]
    have h2 : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by
      push_cast
      ring
    rw [h2, h1, mul_one]
  have hprod : ∀ k, pw (u * (((m + 1) / 2 : ℕ) : ZMod m) - k) =
      c / pw (u * (((m + 1) / 2 : ℕ) : ZMod m) + k) := by
    intro k
    rw [eq_div_iff (hpwne _), ← hpwadd, ← hu]
    congr 1
    linear_combination htt
  refine ⟨fun i => f p (pw i) + f p (-pw i), fun i => f p (pw i) - f p (-pw i),
    u * (((m + 1) / 2 : ℕ) : ZMod m),
    det_reduction m hpm hneg pw hpw0 hpwsub hpwinj hpwchi, hsum, ?_, ?_⟩
  · intro k
    show f p (pw (u * (((m + 1) / 2 : ℕ) : ZMod m) - k)) -
        f p (-pw (u * (((m + 1) / 2 : ℕ) : ZMod m) - k)) =
      f p (pw (u * (((m + 1) / 2 : ℕ) : ZMod m) + k)) -
        f p (-pw (u * (((m + 1) / 2 : ℕ) : ZMod m) + k))
    rw [hprod k]
    have hx := hpwne (u * (((m + 1) / 2 : ℕ) : ZMod m) + k)
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [← neg_div, f_two_div _ hx, f_neg_two_div _ hx, h]
      ring
    · rw [← neg_div, neg_neg, f_two_div _ hx, f_neg_two_div _ hx, h]
      ring
  · intro h8 k
    show f p (pw (u * (((m + 1) / 2 : ℕ) : ZMod m) - k)) +
        f p (-pw (u * (((m + 1) / 2 : ℕ) : ZMod m) - k)) =
      -(f p (pw (u * (((m + 1) / 2 : ℕ) : ZMod m) + k)) +
        f p (-pw (u * (((m + 1) / 2 : ℕ) : ZMod m) + k)))
    rw [hprod k]
    have hx := hpwne (u * (((m + 1) / 2 : ℕ) : ZMod m) + k)
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exfalso
      have hsq : IsSquare (2 : ZMod p) := (quadraticChar_one_iff_isSquare h2ne).1 h
      rw [ZMod.exists_sq_eq_two_iff (by omega)] at hsq
      omega
    · rw [← neg_div, neg_neg, f_two_div _ hx, f_neg_two_div _ hx, h]
      ring

end

end WPB

theorem sunDet_prime_reduction (p m : ℕ) [NeZero m] (hp : p.Prime) (hpm : p = 2 * m + 1)
    (h4 : p % 4 = 3) (h7 : 7 ≤ p) :
    ∃ (fp fm : ZMod m → ℤ) (t : ZMod m),
      sunDet 3 2 p = cmin m fp * cmin m fm ∧
      (∑ k, fm k = 0) ∧
      (∀ k, fm (t - k) = fm (t + k)) ∧
      (p % 8 = 3 → ∀ k, fp (t - k) = - fp (t + k)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact WPB.main m hpm h4 h7

end WPB_part

/-! ## WPC -/

section WPC_part

open Matrix Finset

namespace WPC

/-- An integer matrix whose rows all sum to zero is singular. -/
lemma det_eq_zero_of_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℤ) (h : ∀ i, ∑ j, M i j = 0) : M.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h1
    have := congrFun h1 (Classical.arbitrary ι)
    simp at this
  · ext i
    simp [mulVec, dotProduct, h i]

/-- If all column sums vanish, `adjugate A i j` does not depend on `j`. -/
lemma adj_col_const {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hcol : ∀ j, ∑ i, A i j = 0) (i j j' : ι) : adjugate A i j = adjugate A i j' := by
  have : Nonempty ι := ⟨i⟩
  have e : ∀ k, adjugate A i k = adjugate Aᵀ k i := fun k => by
    rw [← adjugate_transpose]; rfl
  rw [e, e, adjugate_apply, adjugate_apply]
  have hsplit : (Pi.single j (1:ℤ) : ι → ℤ) =
      (Pi.single j 1 - Pi.single j' 1) + Pi.single j' 1 := by abel
  conv_lhs => rw [hsplit]
  rw [det_updateRow_add, det_eq_zero_of_rowsum _ ?_, zero_add]
  intro k
  by_cases hk : k = i
  · subst hk
    simp [updateRow_self, Finset.sum_sub_distrib]
  · simp [updateRow_ne hk, transpose_apply, hcol k]

variable {m : ℕ} [NeZero m]

/-- The principal minor at `0` is the `(0,0)` entry of the adjugate. -/
lemma minor_eq_adj (B : Matrix (ZMod m) (ZMod m) ℤ) :
    Matrix.det (Matrix.of fun (i j : {k : ZMod m // k ≠ 0}) => B (i : ZMod m) (j : ZMod m)) =
      adjugate B (0 : ZMod m) (0 : ZMod m) := by
  rw [adjugate_apply,
    Matrix.twoBlockTriangular_det (B.updateRow 0 (Pi.single 0 1)) (fun k => k ≠ 0)]
  · have h2 : (toSquareBlockProp (B.updateRow 0 (Pi.single 0 1)) fun i => ¬ (i ≠ 0)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [not_not] at hi hj
      subst hi; subst hj
      simp [toSquareBlockProp, toBlock]
    rw [h2, det_one, mul_one]
    congr 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [toSquareBlockProp, toBlock, updateRow_ne hi]
  · intro i hi j hj
    rw [not_not] at hi
    subst hi
    simp [updateRow_self, hj]

omit [NeZero m] in
lemma addLeft_pow (t : ZMod m) (n : ℕ) (x : ZMod m) :
    ((Equiv.addLeft t) ^ n) x = (n : ZMod m) * t + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addLeft]
    push_cast; ring

lemma sign_addLeft (hm : Odd m) (t : ZMod m) : Equiv.Perm.sign (Equiv.addLeft t) = 1 := by
  have hpow : (Equiv.addLeft t) ^ m = 1 := by
    ext x
    rw [addLeft_pow]
    simp
  have h := congrArg Equiv.Perm.sign hpow
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addLeft t)) with h1 | h1
  · exact h1
  · rw [h1, hm.neg_one_pow] at h
    exact absurd h (by decide)

end WPC

open WPC in
theorem cmin_shift (m : ℕ) [NeZero m] (hm : Odd m) (c : ZMod m → ℤ) (hc : ∑ k, c k = 0)
    (t : ZMod m) : cmin m (fun k => c (t + k)) = cmin m c := by
  set A : Matrix (ZMod m) (ZMod m) ℤ := Matrix.of fun i j => c (i - j) with hA
  set A' : Matrix (ZMod m) (ZMod m) ℤ := Matrix.of fun i j => c (t + (i - j)) with hA'
  have h1 : cmin m (fun k => c (t + k)) = adjugate A' 0 0 := by
    rw [← minor_eq_adj]; rfl
  have h2 : cmin m c = adjugate A 0 0 := by
    rw [← minor_eq_adj]; rfl
  have hcol : ∀ j, ∑ i, A i j = 0 := by
    intro j
    simp only [hA, Matrix.of_apply]
    rw [← hc]
    exact Fintype.sum_equiv (Equiv.subRight j) _ _ (fun _ => rfl)
  have hmat : A'.updateRow 0 (Pi.single 0 1) =
      (A.updateRow t (Pi.single 0 1)).submatrix (Equiv.addLeft t) id := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp
    · have : t + i ≠ t := by simpa using hi
      simp [updateRow_ne hi, updateRow_ne this, hA, hA', add_sub_assoc]
  rw [h1, h2, adjugate_apply, hmat, det_permute, sign_addLeft hm, ← adjugate_apply,
    adj_col_const A hcol 0 t 0]
  simp

end WPC_part

/-! ## WPD -/

section WPD_part

open Matrix Finset

namespace WPD

/-- An explicit equivalence between `Fin 2` and a two-element subtype. -/
def pairEquiv {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    Fin 2 ≃ {i : ι // i = a ∨ i = b} where
  toFun := ![⟨a, Or.inl rfl⟩, ⟨b, Or.inr rfl⟩]
  invFun := fun i => if i.1 = a then 0 else 1
  left_inv := by
    intro k; fin_cases k <;> simp [hab.symm]
  right_inv := by
    rintro ⟨i, rfl | rfl⟩ <;> simp [hab.symm]

lemma invOf_skew {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) [Invertible A]
    (hA : Aᵀ = -A) : (⅟A)ᵀ = -⅟A := by
  rw [invOf_eq_nonsing_inv, transpose_nonsing_inv, hA]
  apply Matrix.inv_eq_left_inv
  rw [neg_mul_neg, inv_mul_of_invertible]

theorem det_skew_isSquare_aux (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → ∀ N : Matrix ι ι ℚ, Nᵀ = -N → IsSquare N.det := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hcard N hN
  have hent : ∀ i j, N j i = - N i j := fun i j => by
    have := congrFun (congrFun hN i) j
    simpa using this
  have hdiag : ∀ i, N i i = 0 := fun i => by have := hent i i; linarith
  by_cases h0 : N = 0
  · subst h0
    cases isEmpty_or_nonempty ι with
    | inl _ => rw [det_isEmpty]; exact ⟨1, by simp⟩
    | inr _ => rw [det_zero]; exact ⟨0, by simp⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, N a b ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h0 (Matrix.ext hc)
  have hne : a ≠ b := by
    rintro rfl; exact hab (hdiag a)
  let p : ι → Prop := fun i => i = a ∨ i = b
  let e : {i // p i} ⊕ {i // ¬ p i} ≃ ι := Equiv.sumCompl p
  let M := N.submatrix e e
  have hdet : N.det = M.det := (det_submatrix_equiv_self e N).symm
  have hblk : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (fromBlocks_toBlocks M).symm
  set A := M.toBlocks₁₁ with hAdef
  set B := M.toBlocks₁₂ with hBdef
  set C := M.toBlocks₂₁ with hCdef
  set D := M.toBlocks₂₂ with hDdef
  have hAt : Aᵀ = -A := by
    ext i j; exact hent _ _
  have hBt : Bᵀ = -C := by
    ext i j; exact hent _ _
  have hCt : Cᵀ = -B := by
    ext i j; exact hent _ _
  have hDt : Dᵀ = -D := by
    ext i j; exact hent _ _
  have hdetA : A.det = N a b ^ 2 := by
    rw [← det_submatrix_equiv_self (pairEquiv a b hne) A, det_fin_two]
    simp [A, M, e, toBlocks₁₁, pairEquiv, hdiag, hent a b]
    ring
  let _ : Invertible A := invertibleOfIsUnitDet A
    (isUnit_iff_ne_zero.mpr (by rw [hdetA]; exact pow_ne_zero 2 hab))
  have hS : (D - C * ⅟A * B)ᵀ = -(D - C * ⅟A * B) := by
    rw [transpose_sub, transpose_mul, transpose_mul, hDt, invOf_skew A hAt, hBt, hCt]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    abel
  have hlt : Fintype.card {i // ¬ p i} < n := by
    rw [← hcard]
    exact Fintype.card_subtype_lt (x := a) (by simp [p])
  rw [hdet, hblk, det_fromBlocks₁₁, hdetA]
  exact (IsSquare.sq (N a b)).mul (ih _ hlt {i // ¬ p i} rfl _ hS)

theorem det_skew_isSquare {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℚ)
    (hN : Nᵀ = -N) : IsSquare N.det :=
  det_skew_isSquare_aux _ ι rfl N hN

theorem det_skew_isSquare_int {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℤ)
    (hN : Nᵀ = -N) : ∃ w : ℤ, N.det = w ^ 2 := by
  have hQ : IsSquare ((N.det : ℤ) : ℚ) := by
    rw [Int.cast_det]
    apply det_skew_isSquare
    rw [← transpose_map, hN]
    ext i j; simp
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hQ
  exact ⟨w, by rw [hw, sq]⟩

end WPD

theorem cmin_odd (m : ℕ) [NeZero m] (hm : Odd m) (g : ZMod m → ℤ) (hg : ∀ k, g (-k) = - g k) :
    ∃ w : ℤ, cmin m g = w ^ 2 := by
  unfold cmin
  apply WPD.det_skew_isSquare_int
  ext i j
  simp only [transpose_apply, of_apply, neg_apply]
  rw [← neg_sub, hg]

end WPD_part

/-! ## WPE -/

section WPE_part

open Matrix

namespace WPE

/-! ### A block determinant -/

theorem det_fromBlocks_XYYX {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X Y : Matrix n n R) : (fromBlocks X Y Y X).det = (X + Y).det * (X - Y).det := by
  have h1 : fromBlocks (1 : Matrix n n R) 0 1 1 * fromBlocks X Y Y X *
      fromBlocks (1 : Matrix n n R) 0 (-1) 1 = fromBlocks (X - Y) Y 0 (X + Y) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · simp [sub_eq_add_neg]
    · simp
    · simp [add_comm]
      abel
    · simp [add_comm]
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at h2
  simp only [det_one, one_mul, mul_one] at h2
  rw [h2, mul_comm]

/-! ### The index bijection `Fin h ⊕ Fin h ≃ {k : ZMod (2 h + 1) // k ≠ 0}` -/

section Index

variable (h : ℕ)

/-- The residue class `i + 1` attached to the 0-based index `i`. -/
def a (i : Fin h) : ZMod (2 * h + 1) := (((i : ℕ) + 1 : ℕ) : ZMod (2 * h + 1))

theorem a_ne_zero (i : Fin h) : a h i ≠ 0 := by
  intro h0
  have hd : (2 * h + 1) ∣ ((i : ℕ) + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have h1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  have h2 := i.2
  omega

theorem a_inj {i j : Fin h} (hij : a h i = a h j) : i = j := by
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
  have hi := i.2
  have hj := j.2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact Fin.ext (by omega)

theorem a_ne_neg (i j : Fin h) : a h i ≠ - a h j := by
  intro h0
  rw [eq_neg_iff_add_eq_zero] at h0
  have h1 : ((((i : ℕ) + 1) + ((j : ℕ) + 1) : ℕ) : ZMod (2 * h + 1)) = 0 := by
    rw [Nat.cast_add]; exact h0
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h1
  have h2 := Nat.le_of_dvd (by omega) hd
  have hi := i.2
  have hj := j.2
  omega

/-- `inl i ↦ a i`, `inr i ↦ - a i`. -/
def f : Fin h ⊕ Fin h → {k : ZMod (2 * h + 1) // k ≠ 0} :=
  Sum.elim (fun i => ⟨a h i, a_ne_zero h i⟩)
    (fun i => ⟨- a h i, neg_ne_zero.mpr (a_ne_zero h i)⟩)

theorem f_injective : Function.Injective (f h) := by
  rintro (i | i) (j | j) hij
  · have h1 : a h i = a h j := congrArg Subtype.val hij
    rw [a_inj h h1]
  · have h1 : a h i = - a h j := congrArg Subtype.val hij
    exact absurd h1 (a_ne_neg h i j)
  · have h1 : - a h i = a h j := congrArg Subtype.val hij
    exact absurd h1.symm (a_ne_neg h j i)
  · have h1 : - a h i = - a h j := congrArg Subtype.val hij
    rw [a_inj h (neg_injective h1)]

theorem f_bijective : Function.Bijective (f h) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨f_injective h, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card,
    Fintype.card_subtype_eq]
  omega

/-- The index bijection. -/
noncomputable def e : Fin h ⊕ Fin h ≃ {k : ZMod (2 * h + 1) // k ≠ 0} :=
  Equiv.ofBijective (f h) (f_bijective h)

theorem e_inl (i : Fin h) : ((e h (Sum.inl i) : {k : ZMod (2 * h + 1) // k ≠ 0}) : ZMod _) = a h i :=
  rfl

theorem e_inr (i : Fin h) :
    ((e h (Sum.inr i) : {k : ZMod (2 * h + 1) // k ≠ 0}) : ZMod _) = - a h i :=
  rfl

/-- `P i j = g (a i - a j) + g (a i + a j)`. -/
def Pm (g : ZMod (2 * h + 1) → ℤ) : Matrix (Fin h) (Fin h) ℤ :=
  Matrix.of fun i j => g (a h i - a h j) + g (a h i + a h j)

/-- `M i j = g (a i - a j) - g (a i + a j)`. -/
def Mm (g : ZMod (2 * h + 1) → ℤ) : Matrix (Fin h) (Fin h) ℤ :=
  Matrix.of fun i j => g (a h i - a h j) - g (a h i + a h j)

/-- Step 1: block decomposition of the minor. -/
theorem cmin_block (g : ZMod (2 * h + 1) → ℤ) (hg : ∀ k, g (-k) = g k) :
    cmin (2 * h + 1) g = (Pm h g).det * (Mm h g).det := by
  unfold cmin
  rw [← det_submatrix_equiv_self (e h)]
  have hsub : (Matrix.of fun (i j : {k : ZMod (2 * h + 1) // k ≠ 0}) =>
      g ((i : ZMod (2 * h + 1)) - (j : ZMod (2 * h + 1)))).submatrix (e h) (e h)
      = fromBlocks (Matrix.of fun i j : Fin h => g (a h i - a h j))
          (Matrix.of fun i j : Fin h => g (a h i + a h j))
          (Matrix.of fun i j : Fin h => g (a h i + a h j))
          (Matrix.of fun i j : Fin h => g (a h i - a h j)) := by
    ext (i | i) (j | j)
    · simp [e_inl]
    · simp [e_inl, e_inr]
    · simp only [submatrix_apply, of_apply, e_inl, e_inr, fromBlocks_apply₂₁]
      rw [← hg]
      congr 1
      ring
    · simp only [submatrix_apply, of_apply, e_inr, fromBlocks_apply₂₂]
      rw [← hg]
      congr 1
      ring
  rw [hsub, det_fromBlocks_XYYX]
  rfl

/-- Sum of a function over the nonzero residues, split along `± a i`. -/
theorem sum_ne_zero (F : ZMod (2 * h + 1) → ℤ) :
    ∑ k, F k = F 0 + ∑ l : Fin h, (F (a h l) + F (- a h l)) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne F 0, ← Equiv.sum_comp (e h), Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

/-- Column sums of `P`. -/
theorem colsum_P (g : ZMod (2 * h + 1) → ℤ) (hg : ∀ k, g (-k) = g k) (hs : ∑ k, g k = 0)
    (y : ZMod (2 * h + 1)) :
    ∑ l : Fin h, (g (a h l - y) + g (a h l + y)) = - g y := by
  have h1 : ∑ k, g (k + y) = 0 := by
    rw [← hs]
    exact Equiv.sum_comp (Equiv.addRight y) g
  rw [sum_ne_zero h (fun k => g (k + y))] at h1
  have h2 : ∀ l : Fin h, g (- a h l + y) = g (a h l - y) := by
    intro l
    rw [← hg]
    congr 1
    ring
  simp only [h2, zero_add] at h1
  have h3 : ∑ l : Fin h, (g (a h l - y) + g (a h l + y)) =
      ∑ l : Fin h, (g (a h l + y) + g (a h l - y)) :=
    Finset.sum_congr rfl fun l _ => add_comm _ _
  rw [h3]
  linarith

end Index

/-! ### The intertwining matrix `D` -/

/-- Entries of `D` with natural-number indices (0-based). -/
def dN (h k j : ℕ) : ℤ :=
  (if k = j + 1 then 1 else 0) - (if k + 1 = j then 1 else 0) -
    (if k + 1 = h ∧ j + 1 = h then 1 else 0)

/-- `D[k,j] = [k = j+1] - [k = j-1] - [k = h and j = h]` (1-based). -/
def Dm (h : ℕ) : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun k j => dN h (k : ℕ) (j : ℕ)

theorem sum_range_eq (F : ℕ → ℤ) (h n : ℕ) :
    ∑ k ∈ Finset.range h, (if k = n then F k else 0) = if n < h then F n else 0 := by
  rw [Finset.sum_ite_eq']
  simp

theorem sum_range_succ_eq (F : ℕ → ℤ) (h n : ℕ) :
    ∑ k ∈ Finset.range h, (if k + 1 = n then F (k + 1) else 0) =
      if 1 ≤ n ∧ n ≤ h then F n else 0 := by
  rcases n with _ | n
  · simp
  · have h1 : ∀ k, (if k + 1 = n + 1 then F (k + 1) else 0) = if k = n then F (k + 1) else 0 := by
      intro k
      simp
    simp only [h1]
    rw [sum_range_eq (fun k => F (k + 1)) h n]
    by_cases hn : n < h
    · rw [if_pos hn, if_pos (by omega)]
    · rw [if_neg hn, if_neg (by omega)]

/-- The action of `D` on columns: `∑_k F (k+1) D[k,j]`. -/
theorem sum_col (F : ℕ → ℤ) (h j : ℕ) (hj : j < h) :
    ∑ k ∈ Finset.range h, F (k + 1) * dN h k j =
      (if j + 2 ≤ h then F (j + 2) else 0) - (if 1 ≤ j then F j else 0) -
        (if j + 1 = h then F h else 0) := by
  simp only [dN, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [sum_range_eq (fun k => F (k + 1)) h (j + 1), sum_range_succ_eq F h j]
  have e1 : (if j + 1 < h then F (j + 1 + 1) else 0) = if j + 2 ≤ h then F (j + 2) else 0 := by
    by_cases h1 : j + 1 < h
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  have e2 : (if 1 ≤ j ∧ j ≤ h then F j else 0) = if 1 ≤ j then F j else 0 := by
    by_cases h1 : 1 ≤ j
    · rw [if_pos ⟨h1, by omega⟩, if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
  rw [e1, e2]
  congr 1
  · by_cases h1 : j + 1 = h
    · simp only [h1, and_true, if_true]
      rw [sum_range_succ_eq F h h]
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · omega
      · rw [if_pos ⟨h0, le_refl _⟩]
    · simp [h1]

/-- The action of `D` on rows: `∑_k D[i,k] G (k+1)`. -/
theorem sum_row (G : ℕ → ℤ) (h i : ℕ) (hi : i < h) :
    ∑ k ∈ Finset.range h, dN h i k * G (k + 1) =
      (if 1 ≤ i then G i else 0) - (if i + 2 ≤ h then G (i + 2) else 0) -
        (if i + 1 = h then G h else 0) := by
  have h0 : ∀ k, dN h i k * G (k + 1) =
      (if k + 1 = i then G (k + 1) else 0) - (if k = i + 1 then G (k + 1) else 0) -
        (if k + 1 = h ∧ i + 1 = h then G (k + 1) else 0) := by
    intro k
    have p1 : (i = k + 1) ↔ (k + 1 = i) := eq_comm
    have p2 : (i + 1 = k) ↔ (k = i + 1) := eq_comm
    have p3 : (i + 1 = h ∧ k + 1 = h) ↔ (k + 1 = h ∧ i + 1 = h) := and_comm
    simp only [dN, sub_mul, ite_mul, one_mul, zero_mul, p1, p2, p3]
  simp only [h0, Finset.sum_sub_distrib]
  rw [sum_range_eq (fun k => G (k + 1)) h (i + 1), sum_range_succ_eq G h i]
  have e1 : (if i + 1 < h then G (i + 1 + 1) else 0) = if i + 2 ≤ h then G (i + 2) else 0 := by
    by_cases h1 : i + 1 < h
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  have e2 : (if 1 ≤ i ∧ i ≤ h then G i else 0) = if 1 ≤ i then G i else 0 := by
    by_cases h1 : 1 ≤ i
    · rw [if_pos ⟨h1, by omega⟩, if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
  rw [e1, e2]
  congr 1
  · by_cases h1 : i + 1 = h
    · simp only [h1, and_true, if_true]
      rw [sum_range_succ_eq G h h]
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · omega
      · rw [if_pos ⟨h0, le_refl _⟩]
    · simp [h1]

theorem col_closed (F : ℕ → ℤ) (h j : ℕ) (hj : j < h) (hF0 : F 0 = 0)
    (hFh : F (h + 1) = - F h) :
    (if j + 2 ≤ h then F (j + 2) else 0) - (if 1 ≤ j then F j else 0) -
        (if j + 1 = h then F h else 0) = F (j + 2) - F j := by
  have e1 : (if 1 ≤ j then F j else 0) = F j := by
    by_cases h1 : 1 ≤ j
    · rw [if_pos h1]
    · have : j = 0 := by omega
      rw [if_neg h1, this, hF0]
  rw [e1]
  by_cases h1 : j + 1 = h
  · rw [if_neg (by omega), if_pos h1]
    have : j + 2 = h + 1 := by omega
    rw [this, hFh]
    ring
  · rw [if_pos (by omega), if_neg h1]
    ring

theorem row_closed (G : ℕ → ℤ) (h i : ℕ) (hi : i < h) (c : ℤ) (hG0 : G 0 = 2 * c)
    (hGh : G (h + 1) = G h) :
    ((if 1 ≤ i then G i else 0) - (if i + 2 ≤ h then G (i + 2) else 0) -
        (if i + 1 = h then G h else 0)) +
      2 * ((if 1 ≤ i then 1 else 0) - (if i + 2 ≤ h then 1 else 0) -
        (if i + 1 = h then 1 else 0)) * (-c) = G i - G (i + 2) := by
  have e2 : (if i + 2 ≤ h then G (i + 2) else 0) + (if i + 1 = h then G h else 0) = G (i + 2) := by
    by_cases h1 : i + 1 = h
    · rw [if_neg (by omega), if_pos h1]
      have : i + 2 = h + 1 := by omega
      rw [this, hGh]
      ring
    · rw [if_pos (by omega), if_neg h1]
      ring
  have e3 : (if i + 2 ≤ h then (1 : ℤ) else 0) + (if i + 1 = h then 1 else 0) = 1 := by
    by_cases h1 : i + 1 = h
    · rw [if_neg (by omega), if_pos h1]
      ring
    · rw [if_pos (by omega), if_neg h1]
      ring
  by_cases h1 : 1 ≤ i
  · rw [if_pos h1, if_pos h1]
    linear_combination (-1 : ℤ) * e2 + 2 * c * e3
  · have h2 : i = 0 := by omega
    rw [if_neg h1, if_neg h1]
    subst h2
    linear_combination (-1 : ℤ) * e2 + 2 * c * e3 - hG0

/-! ### `det D ≠ 0` -/

/-- Extension of a vector by zero to all natural indices. -/
def Vext {h : ℕ} (v : Fin h → ℤ) (n : ℕ) : ℤ := if hn : n < h then v ⟨n, hn⟩ else 0

theorem Vext_lt {h : ℕ} (v : Fin h → ℤ) (i : Fin h) : Vext v (i : ℕ) = v i := by
  unfold Vext
  rw [dif_pos i.2]

theorem Vext_ge {h : ℕ} (v : Fin h → ℤ) (n : ℕ) (hn : h ≤ n) : Vext v n = 0 := by
  unfold Vext
  rw [dif_neg (by omega)]

theorem Dm_mulVec_eq_zero (h : ℕ) (v : Fin h → ℤ) (hv : Dm h *ᵥ v = 0) : v = 0 := by
  have hrow : ∀ i, i < h →
      (if 1 ≤ i then Vext v (i - 1) else 0) - (if i + 2 ≤ h then Vext v (i + 1) else 0) -
        (if i + 1 = h then Vext v (h - 1) else 0) = 0 := by
    intro i hi
    have h1 : ∑ k : Fin h, Dm h ⟨i, hi⟩ k * v k = 0 := congrFun hv ⟨i, hi⟩
    have h2 : ∑ k : Fin h, Dm h ⟨i, hi⟩ k * v k =
        ∑ k ∈ Finset.range h, dN h i k * Vext v (k + 1 - 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => dN h i k * Vext v (k + 1 - 1)) h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel, Vext_lt]
      rfl
    have h3 : ∑ k ∈ Finset.range h, dN h i k * Vext v (k + 1 - 1) =
        (if 1 ≤ i then Vext v (i - 1) else 0) -
          (if i + 2 ≤ h then Vext v (i + 2 - 1) else 0) -
          (if i + 1 = h then Vext v (h - 1) else 0) :=
      sum_row (fun n => Vext v (n - 1)) h i hi
    have s1 : i + 2 - 1 = i + 1 := by omega
    rw [s1] at h3
    rw [← h3, ← h2]
    exact h1
  -- first row
  have hA : 2 ≤ h → Vext v 1 = 0 := by
    intro h2
    have h3 := hrow 0 (by omega)
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at h3
    linarith
  -- middle rows
  have hB : ∀ i, i + 3 ≤ h → Vext v (i + 2) = Vext v i := by
    intro i hi
    have h3 := hrow (i + 1) (by omega)
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at h3
    have s1 : i + 1 + 1 = i + 2 := by omega
    rw [s1] at h3
    linarith
  -- last row
  have hC : 1 ≤ h → (if 2 ≤ h then Vext v (h - 2) else 0) = Vext v (h - 1) := by
    intro h1
    have h3 := hrow (h - 1) (by omega)
    have c2 : ¬ (h - 1 + 2 ≤ h) := by omega
    have c3 : h - 1 + 1 = h := by omega
    rw [if_neg c2, if_pos c3] at h3
    by_cases h2 : 2 ≤ h
    · have c1 : 1 ≤ h - 1 := by omega
      rw [if_pos c1] at h3
      have s1 : h - 1 - 1 = h - 2 := by omega
      rw [s1] at h3
      rw [if_pos h2]
      linarith
    · have c1 : ¬ (1 ≤ h - 1) := by omega
      rw [if_neg c1] at h3
      rw [if_neg h2]
      linarith
  -- odd indices vanish
  have hodd : ∀ k, Vext v (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      by_cases h2 : 2 ≤ h
      · exact hA h2
      · exact Vext_ge v _ (by omega)
    | succ k ih =>
      by_cases h2 : 2 * (k + 1) + 1 < h
      · have s1 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
        rw [s1, hB (2 * k + 1) (by omega), ih]
      · exact Vext_ge v _ (by omega)
  -- the last two entries vanish
  have hlast : (1 ≤ h → Vext v (h - 1) = 0) ∧ (2 ≤ h → Vext v (h - 2) = 0) := by
    by_cases h2 : 2 ≤ h
    · have h3 := hC (by omega)
      rw [if_pos h2] at h3
      rcases Nat.even_or_odd h with ⟨r, hr⟩ | ⟨r, hr⟩
      · have s1 : h - 1 = 2 * (r - 1) + 1 := by omega
        have h4 : Vext v (h - 1) = 0 := by rw [s1]; exact hodd _
        exact ⟨fun _ => h4, fun _ => by rw [h3]; exact h4⟩
      · have s1 : h - 2 = 2 * (r - 1) + 1 := by omega
        have h4 : Vext v (h - 2) = 0 := by rw [s1]; exact hodd _
        exact ⟨fun _ => by rw [← h3]; exact h4, fun _ => h4⟩
    · refine ⟨fun h1 => ?_, fun h3 => absurd h3 h2⟩
      have h3 := hC h1
      rw [if_neg h2] at h3
      exact h3.symm
  -- downward induction
  have hdown : ∀ n, (∀ i, i + n + 1 = h → Vext v i = 0) ∧ (∀ i, i + n + 2 = h → Vext v i = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have s1 : i = h - 1 := by omega
        rw [s1]
        exact hlast.1 (by omega)
      · have s1 : i = h - 2 := by omega
        rw [s1]
        exact hlast.2 (by omega)
    | succ n ih =>
      refine ⟨fun i hi => ih.2 i (by omega), fun i hi => ?_⟩
      rw [← hB i (by omega)]
      exact ih.1 (i + 2) (by omega)
  funext i
  have h1 := (hdown (h - 1 - (i : ℕ))).1 (i : ℕ) (by have := i.2; omega)
  rw [Vext_lt] at h1
  exact h1

theorem det_Dm_ne_zero (h : ℕ) : (Dm h).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hDv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv (Dm_mulVec_eq_zero h v hDv)

/-! ### The matrix `1 + 2 J` -/

/-- `2 J`, with `J` the all-ones matrix. -/
def Jm (h : ℕ) : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun _ _ => 2

/-- `1 + 2 J`, with `J` the all-ones matrix. -/
def Km (h : ℕ) : Matrix (Fin h) (Fin h) ℤ := 1 + Jm h

theorem det_Km (h : ℕ) : (Km h).det = 2 * (h : ℤ) + 1 := by
  have h1 : Km h = 1 + replicateCol Unit (fun _ : Fin h => (2 : ℤ)) *
      replicateRow Unit (fun _ : Fin h => (1 : ℤ)) := by
    ext i j
    simp [Km, Jm, Matrix.mul_apply]
  rw [h1, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  ring

/-! ### The intertwining identity -/

section Star

variable (h : ℕ) (g : ZMod (2 * h + 1) → ℤ)

/-- Row `x` of `M`, extended to all natural column indices. -/
def Fext (x : ZMod (2 * h + 1)) (n : ℕ) : ℤ :=
  g (x - (n : ZMod (2 * h + 1))) - g (x + (n : ZMod (2 * h + 1)))

/-- Column `y` of `P`, extended to all natural row indices. -/
def Gext (y : ZMod (2 * h + 1)) (n : ℕ) : ℤ :=
  g ((n : ZMod (2 * h + 1)) - y) + g ((n : ZMod (2 * h + 1)) + y)

theorem cast_h_succ : ((h + 1 : ℕ) : ZMod (2 * h + 1)) = - ((h : ℕ) : ZMod (2 * h + 1)) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
  have h1 : h + 1 + h = 2 * h + 1 := by ring
  rw [h1]
  exact ZMod.natCast_self _

theorem Fext_zero (x : ZMod (2 * h + 1)) : Fext h g x 0 = 0 := by
  simp [Fext]

theorem Fext_succ (x : ZMod (2 * h + 1)) : Fext h g x (h + 1) = - Fext h g x h := by
  unfold Fext
  rw [cast_h_succ, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem Gext_zero (hg : ∀ k, g (-k) = g k) (y : ZMod (2 * h + 1)) :
    Gext h g y 0 = 2 * g y := by
  simp [Gext, hg]
  ring

theorem Gext_succ (hg : ∀ k, g (-k) = g k) (y : ZMod (2 * h + 1)) :
    Gext h g y (h + 1) = Gext h g y h := by
  unfold Gext
  rw [cast_h_succ]
  have h1 : g (-((h : ℕ) : ZMod (2 * h + 1)) - y) = g (((h : ℕ) : ZMod (2 * h + 1)) + y) := by
    rw [← hg]
    congr 1
    ring
  have h2 : g (-((h : ℕ) : ZMod (2 * h + 1)) + y) = g (((h : ℕ) : ZMod (2 * h + 1)) - y) := by
    rw [← hg]
    congr 1
    ring
  rw [h1, h2]
  ring

theorem Mm_mul_Dm_apply (i j : Fin h) :
    (Mm h g * Dm h) i j = Fext h g (a h i) ((j : ℕ) + 2) - Fext h g (a h i) (j : ℕ) := by
  rw [Matrix.mul_apply]
  have h1 : ∑ k : Fin h, Mm h g i k * Dm h k j =
      ∑ k ∈ Finset.range h, Fext h g (a h i) (k + 1) * dN h k (j : ℕ) :=
    Fin.sum_univ_eq_sum_range (fun k => Fext h g (a h i) (k + 1) * dN h k (j : ℕ)) h
  rw [h1, sum_col _ h j j.2, col_closed _ h j j.2 (Fext_zero h g _) (Fext_succ h g _)]

theorem Dm_mul_Pm_apply (i j : Fin h) :
    (Dm h * Pm h g) i j =
      (if 1 ≤ (i : ℕ) then Gext h g (a h j) (i : ℕ) else 0) -
        (if (i : ℕ) + 2 ≤ h then Gext h g (a h j) ((i : ℕ) + 2) else 0) -
        (if (i : ℕ) + 1 = h then Gext h g (a h j) h else 0) := by
  rw [Matrix.mul_apply]
  have h1 : ∑ k : Fin h, Dm h i k * Pm h g k j =
      ∑ k ∈ Finset.range h, dN h (i : ℕ) k * Gext h g (a h j) (k + 1) :=
    Fin.sum_univ_eq_sum_range (fun k => dN h (i : ℕ) k * Gext h g (a h j) (k + 1)) h
  rw [h1, sum_row _ h i i.2]

theorem Dm_rowsum (i : Fin h) :
    ∑ k : Fin h, Dm h i k =
      (if 1 ≤ (i : ℕ) then 1 else 0) - (if (i : ℕ) + 2 ≤ h then 1 else 0) -
        (if (i : ℕ) + 1 = h then 1 else 0) := by
  have h2 := sum_row (fun _ => (1 : ℤ)) h i i.2
  simp only [mul_one] at h2
  rw [← h2]
  exact Fin.sum_univ_eq_sum_range (fun k => dN h (i : ℕ) k) h

/-- (★): `M * D = D * (1 + 2 J) * P`. -/
theorem star (hg : ∀ k, g (-k) = g k) (hs : ∑ k, g k = 0) :
    Mm h g * Dm h = Dm h * Km h * Pm h g := by
  ext i j
  rw [Mm_mul_Dm_apply]
  have h1 : Dm h * Km h * Pm h g =
      Dm h * Pm h g + Dm h * Jm h * Pm h g := by
    rw [Km, mul_add, mul_one, add_mul]
  have h2 : (Dm h * Jm h * Pm h g) i j =
      2 * (∑ k : Fin h, Dm h i k) * (- g (a h j)) := by
    rw [← colsum_P h g hg hs (a h j)]
    have hin : ∑ k : Fin h, Dm h i k * 2 = (∑ k : Fin h, Dm h i k) * 2 :=
      (Finset.sum_mul _ _ _).symm
    have hP : ∑ l : Fin h, Pm h g l j =
        ∑ l : Fin h, (g (a h l - a h j) + g (a h l + a h j)) := rfl
    simp only [Matrix.mul_apply, Jm, of_apply]
    rw [hin, ← Finset.mul_sum, hP]
    ring
  rw [h1, Matrix.add_apply, h2, Dm_mul_Pm_apply, Dm_rowsum,
    row_closed (Gext h g (a h j)) h i i.2 (g (a h j)) (Gext_zero h g hg _) (Gext_succ h g hg _)]
  simp only [Fext, Gext, a]
  push_cast
  have e1 : ((i : ℕ) : ZMod (2 * h + 1)) + 1 - (((j : ℕ) : ZMod (2 * h + 1)) + 2) =
      ((i : ℕ) : ZMod (2 * h + 1)) - (((j : ℕ) : ZMod (2 * h + 1)) + 1) := by ring
  have e2 : ((i : ℕ) : ZMod (2 * h + 1)) + 1 + (((j : ℕ) : ZMod (2 * h + 1)) + 2) =
      ((i : ℕ) : ZMod (2 * h + 1)) + 2 + (((j : ℕ) : ZMod (2 * h + 1)) + 1) := by ring
  have e3 : ((i : ℕ) : ZMod (2 * h + 1)) + 1 - ((j : ℕ) : ZMod (2 * h + 1)) =
      ((i : ℕ) : ZMod (2 * h + 1)) + 2 - (((j : ℕ) : ZMod (2 * h + 1)) + 1) := by ring
  have e4 : ((i : ℕ) : ZMod (2 * h + 1)) + 1 + ((j : ℕ) : ZMod (2 * h + 1)) =
      ((i : ℕ) : ZMod (2 * h + 1)) + (((j : ℕ) : ZMod (2 * h + 1)) + 1) := by ring
  rw [e1, e2, e3, e4]
  ring

/-- Step 2: `det M = m * det P`. -/
theorem det_Mm (hg : ∀ k, g (-k) = g k) (hs : ∑ k, g k = 0) :
    (Mm h g).det = (2 * (h : ℤ) + 1) * (Pm h g).det := by
  have h1 := congrArg Matrix.det (star h g hg hs)
  rw [det_mul, det_mul, det_mul, det_Km] at h1
  have h2 : (Mm h g).det * (Dm h).det = (2 * (h : ℤ) + 1) * (Pm h g).det * (Dm h).det := by
    rw [h1]
    ring
  exact mul_right_cancel₀ (det_Dm_ne_zero h) h2

theorem main (hg : ∀ k, g (-k) = g k) (hs : ∑ k, g k = 0) :
    cmin (2 * h + 1) g = ((2 * h + 1 : ℕ) : ℤ) * (Pm h g).det ^ 2 := by
  rw [cmin_block h g hg, det_Mm h g hg hs]
  push_cast
  ring

end Star

end WPE

theorem cmin_even (m : ℕ) [NeZero m] (hm : Odd m) (g : ZMod m → ℤ) (hg : ∀ k, g (-k) = g k)
    (hs : ∑ k, g k = 0) : ∃ y : ℤ, cmin m g = (m : ℤ) * y ^ 2 := by
  obtain ⟨h, rfl⟩ := hm
  exact ⟨(WPE.Pm h g).det, WPE.main h g hg hs⟩

end WPE_part

section Assembly_part

open Matrix Finset

/-! ## Assembly (main session): the two parts of the conjecture -/

private theorem sum_shift {m : ℕ} [NeZero m] (c : ZMod m → ℤ) (t : ZMod m) :
    ∑ k, c (t + k) = ∑ k, c k :=
  Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)

private theorem sunDet_three : sunDet 3 2 3 = 1 := by
  unfold sunDet
  have : IsEmpty ↥(Finset.Icc 2 (3 - 2)) := ⟨fun x => by
    have := x.2
    simp at this⟩
  exact Matrix.det_isEmpty

/-- The prime case `p ≥ 7`, `p ≡ 3 (mod 4)`: `{3,2}_p = a * (m * y^2)` with `a = w^2` when `p ≡ 3 (mod 8)`. -/
private theorem prime_case (p m : ℕ) [NeZero m] (hp : p.Prime) (hpm : p = 2 * m + 1)
    (h4 : p % 4 = 3) (h7 : 7 ≤ p) :
    ∃ a y : ℤ, sunDet 3 2 p = a * ((m : ℤ) * y ^ 2) ∧ (p % 8 = 3 → ∃ w : ℤ, a = w ^ 2) := by
  have hodd : Odd m := by rw [Nat.odd_iff]; omega
  obtain ⟨fp, fm, t, hdet, hsum, hsym, hanti⟩ := sunDet_prime_reduction p m hp hpm h4 h7
  obtain ⟨y, hy⟩ := cmin_even m hodd (fun k => fm (t + k))
    (by intro k; simpa [sub_eq_add_neg] using hsym k)
    (by rw [sum_shift]; exact hsum)
  rw [cmin_shift m hodd fm hsum t] at hy
  refine ⟨cmin m fp, y, by rw [hdet, hy], ?_⟩
  intro h8
  have hodd' : ∀ k, (fun k => fp (t + k)) (-k) = - (fun k => fp (t + k)) k := by
    intro k; simpa [sub_eq_add_neg] using hanti h8 k
  have hfp0 : ∑ k, fp k = 0 := by
    have h1 : ∑ k, fp (t + k) = ∑ k, fp (t + -k) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod m)) _ _ (fun _ => rfl)).symm
    have h2 : ∑ k, fp (t + -k) = - ∑ k, fp (t + k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => hodd' k)
    have h3 : ∑ k, fp (t + k) = 0 := by linarith
    rw [← sum_shift fp t]; exact h3
  obtain ⟨w, hw⟩ := cmin_odd m hodd (fun k => fp (t + k)) hodd'
  rw [cmin_shift m hodd fp hfp0 t] at hw
  exact ⟨w, hw⟩

/-- Conjecture 5.1(ii): if `n ≡ 3 (mod 4)` then `φ(n)/2` divides `{3,2}_n`. -/
theorem sun_conj_5_1_ii (n : ℕ) (hn : n % 4 = 3) :
    ((n.totient / 2 : ℕ) : ℤ) ∣ sunDet 3 2 n := by
  by_cases hp : n.Prime
  · by_cases h3 : n = 3
    · subst h3
      rw [sunDet_three, Nat.totient_prime hp]
      norm_num
    · have h7 : 7 ≤ n := by omega
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have : NeZero m := ⟨by omega⟩
      obtain ⟨a, y, hdet, -⟩ := prime_case n m hp hm hn h7
      have htot : n.totient / 2 = m := by rw [Nat.totient_prime hp]; omega
      rw [htot, hdet]
      exact ⟨a * y ^ 2, by ring⟩
  · rw [sunDet_composite n hn hp]
    exact dvd_zero _

/-- Conjecture 5.1(iii): if `n ≡ 3 (mod 8)` then `{3,2}_n = (φ(n)/2) x^2` for some integer `x`. -/
theorem sun_conj_5_1_iii (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : ℤ, sunDet 3 2 n = ((n.totient / 2 : ℕ) : ℤ) * x ^ 2 := by
  have hn4 : n % 4 = 3 := by omega
  by_cases hp : n.Prime
  · by_cases h3 : n = 3
    · subst h3
      refine ⟨1, ?_⟩
      rw [sunDet_three, Nat.totient_prime hp]
      norm_num
    · have h7 : 7 ≤ n := by omega
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have : NeZero m := ⟨by omega⟩
      obtain ⟨a, y, hdet, hsq⟩ := prime_case n m hp hm hn4 h7
      obtain ⟨w, hw⟩ := hsq hn
      have htot : n.totient / 2 = m := by rw [Nat.totient_prime hp]; omega
      refine ⟨w * y, ?_⟩
      rw [htot, hdet, hw]
      ring
  · exact ⟨0, by rw [sunDet_composite n hn4 hp]; ring⟩

end Assembly_part

end Sun51

#print axioms Sun51.sun_conj_5_1_ii
#print axioms Sun51.sun_conj_5_1_iii
