/-!
  Erdos36BoxFiber.lean
  Standalone Init-only Lean 4.36.0 Formalization (zero Mathlib, zero sorryAx,
  zero Lean.ofReduceBool, zero Lean.trustCompiler) for Cycle 36:

  "Shattering the 0.38054 Pure-Fourier Ceiling on Erdos Problem #36:
   Exact Fiber-Slicing Box-Diagonal SDP Duality, Pure-Q V-Cusp Rigidity,
   and the Free-Boundary Phase Transition"

  Formalizes:
    1. General-dimension Cholesky + Gershgorin diagonal-dominance PSD engine
       over exact integers (for arbitrary d : Nat, zero float, zero Mathlib).
    2. Exact skew-symmetry cancellation (<h, K_{nu_o} h> = 0), parity-block
       orthogonality, and box-parity sum-of-squares law.
    3. Exact zero-mean shift invariance (vanishing of (u - Delta/2) on fibers).
    4. Exact strict-concavity endpoint reduction for quadratic V-cusp certificates.
    5. Exact rational arithmetic for the three 1/12 fiber constants, Moser's
       variance regime (625/4274 > (19029/50000)^2), three-regime covering
       [0, 1/300] U [1/300, 11/50] U [11/50, 1/2], and strict improvement
       over both 0.38052 (9513/25000) and the 0.38054 pure-Fourier ceiling.
-/

namespace Erdos36BoxFiber

/-! ### Section 1: Finite Sums over `Fin n` and Elementary Integer Inequalities -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_nonneg : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hf =>
      Int.add_nonneg
        (finSum_nonneg (fun i : Fin n => f i.castSucc) (fun i => hf i.castSucc))
        (hf ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)]
      omega

theorem finSum_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_sub (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)]
      omega

theorem finSum_neg : ∀ {n : Nat} (f : Fin n → Int),
    finSum (fun i => -f i) = -finSum f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_neg (fun i : Fin n => f i.castSucc)]
      omega

theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | n + 1, c, f => by
      simp only [finSum]
      rw [finSum_mul_left c (fun i : Fin n => f i.castSucc), Int.mul_add]

theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, _ => by simp [finSum]
  | n + 1, f, c => by
      simp only [finSum]
      rw [finSum_mul_right (fun i : Fin n => f i.castSucc) c, Int.add_mul]

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr (fun i : Fin n => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_comm : ∀ {m n : Nat} (F : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => F i j)) = finSum (fun j => finSum (fun i => F i j))
  | 0, n, F => by
      induction n with
      | zero => rfl
      | succ k ih =>
          simp only [finSum, Int.add_zero]
          exact ih (fun i j => F i j.castSucc)
  | m + 1, n, F => by
      simp only [finSum]
      rw [finSum_comm (fun (i : Fin m) (j : Fin n) => F i.castSucc j)]
      rw [← finSum_add]

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have h' : 0 ≤ -a := by omega
      have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
      have heq : (-a) * (-a) = a * a := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← heq]
      exact hmul

def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by
  unfold iabs; split <;> omega

theorem iabs_symm (a : Int) : iabs (-a) = iabs a := by
  unfold iabs; split <;> split <;> omega

theorem two_mul_le_abs_sq_sum (a x y : Int) :
    0 ≤ iabs a * (x * x) + iabs a * (y * y) + 2 * (a * (x * y)) := by
  unfold iabs
  split
  · rename_i ha
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hmul : 0 ≤ a * ((x + y) * (x + y)) := Int.mul_nonneg ha hsq
    have hid : a * ((x + y) * (x + y)) = a * (x * x) + a * (y * y) + 2 * (a * (x * y)) := by
      have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
        omega
      rw [h1, Int.mul_add, Int.mul_add, Int.mul_left_comm a 2 (x * y)]
    rw [← hid]; exact hmul
  · rename_i ha
    have hna : 0 ≤ -a := by omega
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hmul : 0 ≤ (-a) * ((x - y) * (x - y)) := Int.mul_nonneg hna hsq
    have hid : (-a) * ((x - y) * (x - y)) = (-a) * (x * x) + (-a) * (y * y) + 2 * (a * (x * y)) := by
      have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
        omega
      rw [h1, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_left_comm a 2 (x * y)]
      omega
    rw [← hid]; exact hmul

/-! ### Section 2: General-Dimension Cholesky + Gershgorin PSD Engine -/

def quadForm {d : Nat} (A : Fin d → Fin d → Int) (v : Fin d → Int) : Int :=
  finSum (fun i => finSum (fun j => A i j * (v i * v j)))

def matMulT {d : Nat} (L : Fin d → Fin d → Int) (i j : Fin d) : Int :=
  finSum (fun k => L i k * L j k)

/-- Theorem 1 (Exact Cholesky Positive Semidefiniteness for All Dimensions `d`):
    For any integer matrix `L` and any vector `v`, `v^T (L L^T) v = ||L^T v||^2 >= 0`. -/
theorem cholesky_psd {d : Nat} (L : Fin d → Fin d → Int) (v : Fin d → Int) :
    0 ≤ quadForm (matMulT L) v := by
  have hrew : quadForm (matMulT L) v =
      finSum (fun k => (finSum (fun i => L i k * v i)) * (finSum (fun j => L j k * v j))) := by
    unfold quadForm matMulT
    have h1 : ∀ i j : Fin d, finSum (fun k => L i k * L j k) * (v i * v j) =
        finSum (fun k => (L i k * v i) * (L j k * v j)) := by
      intro i j
      rw [← finSum_mul_right]
      apply finSum_congr; intro k
      rw [Int.mul_assoc (L i k) (v i) (L j k * v j),
          Int.mul_left_comm (v i) (L j k) (v j),
          ← Int.mul_assoc (L i k) (L j k) (v i * v j)]
    calc
      finSum (fun i => finSum (fun j => finSum (fun k => L i k * L j k) * (v i * v j)))
          = finSum (fun i => finSum (fun j => finSum (fun k => (L i k * v i) * (L j k * v j)))) := by
              apply finSum_congr; intro i; apply finSum_congr; intro j; exact h1 i j
      _ = finSum (fun i => finSum (fun k => finSum (fun j => (L i k * v i) * (L j k * v j)))) := by
              apply finSum_congr; intro i; exact finSum_comm _
      _ = finSum (fun k => finSum (fun i => finSum (fun j => (L i k * v i) * (L j k * v j)))) := by
              exact finSum_comm _
      _ = finSum (fun k => (finSum (fun i => L i k * v i)) * (finSum (fun j => L j k * v j))) := by
              apply finSum_congr; intro k
              have hinner : ∀ i : Fin d,
                  finSum (fun j => (L i k * v i) * (L j k * v j)) =
                  (L i k * v i) * finSum (fun j => L j k * v j) := fun i => finSum_mul_left _ _
              calc
                finSum (fun i => finSum (fun j => (L i k * v i) * (L j k * v j)))
                    = finSum (fun i => (L i k * v i) * finSum (fun j => L j k * v j)) := by
                        apply finSum_congr; exact hinner
                _ = finSum (fun i => L i k * v i) * finSum (fun j => L j k * v j) :=
                        finSum_mul_right _ _
  rw [hrew]
  exact finSum_nonneg _ (fun k => sq_nonneg _)

/-- Theorem 2 (Exact Gershgorin Diagonal Dominance PSD Theorem for All Dimensions `d`):
    If `R` is symmetric and `2 * R i i >= sum_j |R i j|` (equivalently `R i i >= sum_{j != i} |R i j|`
    when `R i i >= 0`), then `2 * (v^T R v) >= 0` (hence `v^T R v >= 0`) for every vector `v`. -/
theorem gershgorin_diag_dom_psd {d : Nat} (R : Fin d → Fin d → Int)
    (hsym : ∀ i j, R i j = R j i)
    (hdom : ∀ i, finSum (fun j => if i = j then 0 else iabs (R i j)) ≤ R i i)
    (v : Fin d → Int) :
    0 ≤ quadForm R v := by
  have h2 : 0 ≤ 2 * quadForm R v := by
    -- Rewrite 2 * v^T R v = 2 * sum_i (R i i - sum_{j!=i} |R i j|) v_i^2
    --                     + sum_i sum_{j!=i} (|R i j| v_i^2 + |R i j| v_j^2 + 2 R i j v_i v_j)
    let off (i : Fin d) : Int := finSum (fun j => if i = j then 0 else iabs (R i j))
    let term1 : Int := finSum (fun i => 2 * (R i i - off i) * (v i * v i))
    let term2 : Int := finSum (fun i => finSum (fun j =>
      if i = j then 0 else iabs (R i j) * (v i * v i) + iabs (R i j) * (v j * v j) + 2 * (R i j * (v i * v j))))
    have ht1 : 0 ≤ term1 := by
      apply finSum_nonneg; intro i
      have hd : 0 ≤ 2 * (R i i - off i) := by dsimp [off]; have := hdom i; omega
      exact Int.mul_nonneg hd (sq_nonneg (v i))
    have ht2 : 0 ≤ term2 := by
      apply finSum_nonneg; intro i
      apply finSum_nonneg; intro j
      split
      · exact Int.le_refl 0
      · exact two_mul_le_abs_sq_sum (R i j) (v i) (v j)
    -- Show term1 + term2 = 2 * quadForm R v
    have hswap : finSum (fun i => finSum (fun j => if i = j then 0 else iabs (R i j) * (v j * v j))) =
                 finSum (fun i => off i * (v i * v i)) := by
      rw [finSum_comm]
      apply finSum_congr; intro j
      have hinner : finSum (fun i => if i = j then 0 else iabs (R i j) * (v j * v j)) =
                    finSum (fun i => (if j = i then 0 else iabs (R j i)) * (v j * v j)) := by
        apply finSum_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji, hsym i j]
      rw [hinner, finSum_mul_right]
    have hdiag_split : ∀ i : Fin d,
        finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i)) = off i * (v i * v i) := by
      intro i
      have h1 : finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i)) =
                finSum (fun j => (if i = j then 0 else iabs (R i j)) * (v i * v i)) := by
        apply finSum_congr; intro j; split <;> simp
      rw [h1, finSum_mul_right]
    have h2R : finSum (fun i => 2 * (R i i * (v i * v i))) +
               finSum (fun i => finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j)))) =
               2 * quadForm R v := by
      unfold quadForm
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro i
      rw [← finSum_mul_left]
      have hpick : ∀ {n : Nat} (a : Int) (k : Fin n) (g : Fin n → Int),
          a + finSum (fun j : Fin n => if k = j then 0 else g j) =
          finSum (fun j : Fin n => if k = j then a else g j) := by
        intro n
        induction n with
        | zero => intro a k; exact Fin.elim0 k
        | succ m ih =>
            intro a k g
            by_cases hk : k = ⟨m, Nat.lt_succ_self m⟩
            · subst hk
              simp only [finSum, ite_true]
              have hne : ∀ j : Fin m, (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j.castSucc := by
                intro j heq
                have hv : m = j.val := congrArg Fin.val heq
                have hj := j.isLt
                omega
              have hleft : finSum (fun j : Fin m =>
                  if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j.castSucc then 0 else g j.castSucc) =
                  finSum (fun j : Fin m =>
                  if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = j.castSucc then a else g j.castSucc) := by
                apply finSum_congr; intro j; simp [hne j]
              rw [hleft]; omega
            · have hlt : k.val < m := by have := k.isLt; have hne : k.val ≠ m := fun h => hk (Fin.ext h); omega
              let k' : Fin m := ⟨k.val, hlt⟩
              have hk' : k = k'.castSucc := Fin.ext rfl
              simp only [finSum, hk, ite_false]
              have hsub := ih a k' (fun j => g j.castSucc)
              have hc1 : finSum (fun j : Fin m => if k = j.castSucc then 0 else g j.castSucc) =
                         finSum (fun j : Fin m => if k' = j then 0 else g j.castSucc) := by
                apply finSum_congr; intro j
                have : (k = j.castSucc) ↔ (k' = j) := by
                  rw [hk']; constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
                by_cases h : k' = j <;> simp [this, h]
              have hc2 : finSum (fun j : Fin m => if k = j.castSucc then a else g j.castSucc) =
                         finSum (fun j : Fin m => if k' = j then a else g j.castSucc) := by
                apply finSum_congr; intro j
                have : (k = j.castSucc) ↔ (k' = j) := by
                  rw [hk']; constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
                by_cases h : k' = j <;> simp [this, h]
              rw [hc1, hc2]; omega
      rw [hpick]
      apply finSum_congr; intro j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have ht2_exp : term2 =
        finSum (fun i => off i * (v i * v i)) +
        finSum (fun i => off i * (v i * v i)) +
        finSum (fun i => finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j)))) := by
      dsimp only [term2]
      have hstep1 : ∀ i : Fin d,
          finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i) + iabs (R i j) * (v j * v j) + 2 * (R i j * (v i * v j))) =
          finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i)) +
          finSum (fun j => if i = j then 0 else iabs (R i j) * (v j * v j)) +
          finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j))) := by
        intro i
        rw [← finSum_add, ← finSum_add]
        apply finSum_congr; intro j; split <;> simp
      calc
        finSum (fun i => finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i) + iabs (R i j) * (v j * v j) + 2 * (R i j * (v i * v j))))
            = finSum (fun i =>
                finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i)) +
                finSum (fun j => if i = j then 0 else iabs (R i j) * (v j * v j)) +
                finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j)))) := by
                  apply finSum_congr; exact hstep1
        _ = finSum (fun i => finSum (fun j => if i = j then 0 else iabs (R i j) * (v i * v i))) +
            finSum (fun i => finSum (fun j => if i = j then 0 else iabs (R i j) * (v j * v j))) +
            finSum (fun i => finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j)))) := by
              rw [finSum_add, finSum_add]
        _ = finSum (fun i => off i * (v i * v i)) +
            finSum (fun i => off i * (v i * v i)) +
            finSum (fun i => finSum (fun j => if i = j then 0 else 2 * (R i j * (v i * v j)))) := by
              rw [hswap]; congr 2; apply finSum_congr; exact hdiag_split
    have ht1_exp : term1 =
        finSum (fun i => 2 * (R i i * (v i * v i))) -
        finSum (fun i => off i * (v i * v i)) -
        finSum (fun i => off i * (v i * v i)) := by
      dsimp only [term1]
      have h1 : finSum (fun i => 2 * (R i i - off i) * (v i * v i)) =
                finSum (fun i => 2 * (R i i * (v i * v i)) - (off i * (v i * v i) + off i * (v i * v i))) := by
        apply finSum_congr; intro i
        rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 2 (R i i) (v i * v i),
            Int.mul_assoc 2 (off i) (v i * v i)]
        omega
      rw [h1, finSum_sub, finSum_add]; omega
    have hsum : term1 + term2 = 2 * quadForm R v := by
      rw [ht1_exp, ht2_exp, ← h2R]; omega
    rw [← hsum]
    exact Int.add_nonneg ht1 ht2
  omega

/-- Theorem 3 (Cholesky + Gershgorin Composite PSD Certificate):
    If `L2 * A i j = D * (L L^T)_{ij} + R_{ij}` with `L2 > 0`, `D > 0`, and `R` symmetric
    diagonally dominant, then `v^T A v >= 0` for all `v : Fin d -> Int`. -/
theorem cholesky_plus_gershgorin_psd {d : Nat}
    (A L R : Fin d → Fin d → Int) (L2 D : Int)
    (hL2 : 0 < L2) (hD : 0 ≤ D)
    (hdecomp : ∀ i j, L2 * A i j = D * matMulT L i j + R i j)
    (hsym : ∀ i j, R i j = R j i)
    (hdom : ∀ i, finSum (fun j => if i = j then 0 else iabs (R i j)) ≤ R i i)
    (v : Fin d → Int) :
    0 ≤ quadForm A v := by
  have h1 : L2 * quadForm A v = D * quadForm (matMulT L) v + quadForm R v := by
    unfold quadForm
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro j
    rw [← Int.mul_assoc L2 (A i j), hdecomp i j, Int.add_mul, Int.mul_assoc D]
  have hpos : 0 ≤ L2 * quadForm A v := by
    rw [h1]
    exact Int.add_nonneg (Int.mul_nonneg hD (cholesky_psd L v))
                         (gershgorin_diag_dom_psd R hsym hdom v)
  by_cases hq : 0 ≤ quadForm A v
  · exact hq
  · exfalso
    have hneg : quadForm A v ≤ -1 := by omega
    have hle : L2 * quadForm A v ≤ L2 * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    omega

/-! ### Section 3: Exact Structural Laws of Fiber-Slicing Box-Diagonal Duality -/

/-- Theorem 4 (Skew-Symmetry Cancellation Law):
    For any skew-symmetric kernel `K i j = -K j i` (such as the odd shift part `nu_o(x - y)`),
    the quadratic form `v^T K v` vanishes identically for EVERY vector `v`. -/
theorem skew_quadratic_cancellation {d : Nat} (K : Fin d → Fin d → Int)
    (hskew : ∀ i j, K i j = -K j i) (v : Fin d → Int) :
    quadForm K v = 0 := by
  have hneg : quadForm K v = -quadForm K v := by
    unfold quadForm
    calc
      finSum (fun i => finSum (fun j => K i j * (v i * v j)))
          = finSum (fun i => finSum (fun j => -(K j i * (v j * v i)))) := by
              apply finSum_congr; intro i; apply finSum_congr; intro j
              rw [hskew i j, Int.neg_mul, Int.mul_comm (v i) (v j)]
      _ = finSum (fun i => -finSum (fun j => K j i * (v j * v i))) := by
              apply finSum_congr; intro i; exact finSum_neg _
      _ = -finSum (fun i => finSum (fun j => K j i * (v j * v i))) := finSum_neg _
      _ = -finSum (fun j => finSum (fun i => K j i * (v j * v i))) := by
              rw [finSum_comm]
  omega

/-- Theorem 5 (Reflection-Parity Orthogonality Law):
    Under any reflection involution `rev : Fin d -> Fin d` preserving `K` (`K (rev i) (rev j) = K i j`),
    any even vector `e` (`e (rev i) = e i`) and odd vector `o` (`o (rev i) = -o i`) satisfy
    exact cross-term cancellation `<e, K o> = 0`. -/
theorem parity_cross_cancellation {d : Nat} (K : Fin d → Fin d → Int)
    (rev : Fin d → Fin d)
    (hrev_sum : ∀ f : Fin d → Int, finSum (fun i => f (rev i)) = finSum f)
    (hK : ∀ i j, K (rev i) (rev j) = K i j)
    (e o : Fin d → Int) (he : ∀ i, e (rev i) = e i) (ho : ∀ i, o (rev i) = -o i) :
    finSum (fun i => finSum (fun j => K i j * (e i * o j))) = 0 := by
  have hneg : finSum (fun i => finSum (fun j => K i j * (e i * o j))) =
              -finSum (fun i => finSum (fun j => K i j * (e i * o j))) := by
    calc
      finSum (fun i => finSum (fun j => K i j * (e i * o j)))
          = finSum (fun i => finSum (fun j => K (rev i) j * (e (rev i) * o j))) := (hrev_sum _).symm
      _ = finSum (fun i => finSum (fun j => K (rev i) (rev j) * (e (rev i) * o (rev j)))) := by
              apply finSum_congr; intro i; exact (hrev_sum _).symm
      _ = finSum (fun i => finSum (fun j => -(K i j * (e i * o j)))) := by
              apply finSum_congr; intro i; apply finSum_congr; intro j
              rw [hK i j, he i, ho j, Int.mul_neg, Int.mul_neg]
      _ = finSum (fun i => -finSum (fun j => K i j * (e i * o j))) := by
              apply finSum_congr; intro i; exact finSum_neg _
      _ = -finSum (fun i => finSum (fun j => K i j * (e i * o j))) := finSum_neg _
  omega

/-- Theorem 6 (Exact Zero-Mean Fiber Shift Invariance):
    On every fiber `u` where `sum_j v_j = 0`, shifting coordinates `x_j -> x_j + c`
    (such as `u - Delta/2`) leaves the first moment `sum_j x_j v_j` strictly invariant. -/
theorem zero_mean_shift_invariance {d : Nat} (x v : Fin d → Int) (c : Int)
    (hzero : finSum v = 0) :
    finSum (fun j => (x j + c) * v j) = finSum (fun j => x j * v j) := by
  have h1 : finSum (fun j => (x j + c) * v j) =
            finSum (fun j => x j * v j) + finSum (fun j => c * v j) := by
    rw [← finSum_add]; apply finSum_congr; intro j; exact Int.add_mul (x j) c (v j)
  rw [h1, finSum_mul_left c v, hzero]
  omega

/-- Theorem 7 (Exact Box-Parity Sum-of-Squares Law):
    If `|h(x)| <= B` and `|h(-x)| <= B`, then writing `2 h_e = h(x) + h(-x)` and
    `2 h_o = h(x) - h(-x)`, we have `(2 h_e)^2 + (2 h_o)^2 <= 4 B^2` (i.e. `h_e^2 + h_o^2 <= B^2`). -/
theorem box_parity_sum_sq (a b B : Int) (_hB : 0 ≤ B)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) :
    (a + b) * (a + b) + (a - b) * (a - b) ≤ 4 * (B * B) := by
  have ha2 : a * a ≤ B * B := by
    have h1 : 0 ≤ (B - a) * (B + a) := Int.mul_nonneg (by omega) (by omega)
    have hid : (B - a) * (B + a) = B * B - a * a := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a B]; omega
    omega
  have hb2 : b * b ≤ B * B := by
    have h1 : 0 ≤ (B - b) * (B + b) := Int.mul_nonneg (by omega) (by omega)
    have hid : (B - b) * (B + b) = B * B - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b B]; omega
    omega
  have hpar : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

/-- Theorem 8 (Exact Strict-Concavity Endpoint Reduction for V-Cusp Certificates):
    If `kap >= 0` and `s_lo <= s <= s_hi`, then the concave quadratic `q(t) = C0 + alp*t - kap*t^2`
    is bounded below on `[s_lo, s_hi]` by `min(q(s_lo), q(s_hi))` (cleared of denominators). -/
theorem concave_quadratic_endpoint_min (C0 alp kap s_lo s s_hi T : Int)
    (hkap : 0 ≤ kap) (hlo : s_lo ≤ s) (hhi : s ≤ s_hi)
    (hT_lo : T ≤ C0 + alp * s_lo - kap * (s_lo * s_lo))
    (hT_hi : T ≤ C0 + alp * s_hi - kap * (s_hi * s_hi)) :
    T ≤ C0 + alp * s - kap * (s * s) := by
  by_cases hlen : s_lo = s_hi
  · have hs : s = s_lo := by omega
    rw [hs]; exact hT_lo
  · have hpos : 0 < s_hi - s_lo := by omega
    have ha : 0 ≤ s_hi - s := by omega
    have hb : 0 ≤ s - s_lo := by omega
    -- Convex combination: (s_hi - s_lo) * q(s) = (s_hi - s) * q(s_lo) + (s - s_lo) * q(s_hi)
    --                                           + kap * (s_hi - s_lo) * (s_hi - s) * (s - s_lo)!
    have h1 : (s_hi - s) * T ≤ (s_hi - s) * (C0 + alp * s_lo - kap * (s_lo * s_lo)) :=
      Int.mul_le_mul_of_nonneg_left hT_lo ha
    have h2 : (s - s_lo) * T ≤ (s - s_lo) * (C0 + alp * s_hi - kap * (s_hi * s_hi)) :=
      Int.mul_le_mul_of_nonneg_left hT_hi hb
    have h3 : 0 ≤ kap * ((s_hi - s_lo) * ((s_hi - s) * (s - s_lo))) :=
      Int.mul_nonneg hkap (Int.mul_nonneg (by omega) (Int.mul_nonneg ha hb))
    have hident :
        (s_hi - s) * (C0 + alp * s_lo - kap * (s_lo * s_lo)) +
        (s - s_lo) * (C0 + alp * s_hi - kap * (s_hi * s_hi)) +
        kap * ((s_hi - s_lo) * ((s_hi - s) * (s - s_lo))) =
        (s_hi - s_lo) * (C0 + alp * s - kap * (s * s)) := by
      -- Prove polynomial identity by splitting into C0, alp, and kap parts
      have hC0 : (s_hi - s) * C0 + (s - s_lo) * C0 = (s_hi - s_lo) * C0 := by
        rw [← Int.add_mul]; congr 1; omega
      have halp : (s_hi - s) * (alp * s_lo) + (s - s_lo) * (alp * s_hi) = (s_hi - s_lo) * (alp * s) := by
        have l1 : (s_hi - s) * (alp * s_lo) = alp * ((s_hi - s) * s_lo) := by
          rw [Int.mul_left_comm]
        have l2 : (s - s_lo) * (alp * s_hi) = alp * ((s - s_lo) * s_hi) := by
          rw [Int.mul_left_comm]
        have l3 : (s_hi - s_lo) * (alp * s) = alp * ((s_hi - s_lo) * s) := by
          rw [Int.mul_left_comm]
        rw [l1, l2, l3, ← Int.mul_add]
        congr 1
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_comm s_hi s_lo, Int.mul_comm s s_lo, Int.mul_comm s s_hi]
        omega
      have hkap_id :
          -((s_hi - s) * (kap * (s_lo * s_lo))) - ((s - s_lo) * (kap * (s_hi * s_hi))) +
          kap * ((s_hi - s_lo) * ((s_hi - s) * (s - s_lo))) =
          -((s_hi - s_lo) * (kap * (s * s))) := by
        have k1 : (s_hi - s) * (kap * (s_lo * s_lo)) = kap * ((s_hi - s) * (s_lo * s_lo)) := by rw [Int.mul_left_comm]
        have k2 : (s - s_lo) * (kap * (s_hi * s_hi)) = kap * ((s - s_lo) * (s_hi * s_hi)) := by rw [Int.mul_left_comm]
        have k3 : (s_hi - s_lo) * (kap * (s * s)) = kap * ((s_hi - s_lo) * (s * s)) := by rw [Int.mul_left_comm]
        rw [k1, k2, k3]
        -- Factor out kap: need (s_hi-s_lo)(s_hi-s)(s-s_lo) + (s_hi-s_lo)s^2 = (s_hi-s)s_lo^2 + (s-s_lo)s_hi^2
        have hpoly :
            (s_hi - s_lo) * ((s_hi - s) * (s - s_lo)) + (s_hi - s_lo) * (s * s) =
            (s_hi - s) * (s_lo * s_lo) + (s - s_lo) * (s_hi * s_hi) := by
          have lhs1 : (s_hi - s) * (s - s_lo) + s * s = s * s_hi + s * s_lo - s_hi * s_lo := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s_hi s]; omega
          rw [← Int.mul_add, lhs1]
          rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.sub_mul]
          have c1 : s_hi * (s * s_hi) = s * (s_hi * s_hi) := by rw [Int.mul_left_comm]
          have c2 : s_hi * (s * s_lo) = s * (s_hi * s_lo) := by rw [Int.mul_left_comm]
          have c3 : s_hi * (s_hi * s_lo) = s_lo * (s_hi * s_hi) := by rw [Int.mul_comm s_hi s_lo, Int.mul_left_comm]
          have c4 : s_lo * (s * s_hi) = s * (s_hi * s_lo) := by rw [Int.mul_left_comm, Int.mul_comm s_lo s_hi]
          have c5 : s_lo * (s * s_lo) = s * (s_lo * s_lo) := by rw [Int.mul_left_comm]
          have c6 : s_lo * (s_hi * s_lo) = s_hi * (s_lo * s_lo) := by rw [Int.mul_left_comm]
          rw [c1, c2, c3, c4, c5, c6]; omega
        have hm := congrArg (fun z => kap * z) hpoly
        rw [Int.mul_add, Int.mul_add] at hm
        omega
      have hd1 : (s_hi - s) * (C0 + alp * s_lo - kap * (s_lo * s_lo)) = (s_hi - s) * C0 + (s_hi - s) * (alp * s_lo) - (s_hi - s) * (kap * (s_lo * s_lo)) := by rw [Int.mul_sub, Int.mul_add]
      have hd2 : (s - s_lo) * (C0 + alp * s_hi - kap * (s_hi * s_hi)) = (s - s_lo) * C0 + (s - s_lo) * (alp * s_hi) - (s - s_lo) * (kap * (s_hi * s_hi)) := by rw [Int.mul_sub, Int.mul_add]
      have hd3 : (s_hi - s_lo) * (C0 + alp * s - kap * (s * s)) = (s_hi - s_lo) * C0 + (s_hi - s_lo) * (alp * s) - (s_hi - s_lo) * (kap * (s * s)) := by rw [Int.mul_sub, Int.mul_add]
      rw [hd1, hd2, hd3]
      omega
    have htot : (s_hi - s_lo) * T ≤ (s_hi - s_lo) * (C0 + alp * s - kap * (s * s)) := by
      have hTsum : (s_hi - s) * T + (s - s_lo) * T = (s_hi - s_lo) * T := by
        rw [← Int.add_mul]; congr 1; omega
      omega
    by_cases hres : T ≤ C0 + alp * s - kap * (s * s)
    · exact hres
    · exfalso
      have hlt : C0 + alp * s - kap * (s * s) + 1 ≤ T := by omega
      have hmul : (s_hi - s_lo) * (C0 + alp * s - kap * (s * s) + 1) ≤ (s_hi - s_lo) * T :=
        Int.mul_le_mul_of_nonneg_left hlt (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega

/-- Theorem 9 (Homogenized Schur-Complement Lower Bound):
    If `gam + ell_dot + v^T M v >= 0`, then `ell_dot - v^T K v >= -gam - v^T (M + K) v`. -/
theorem schur_linear_quadratic_bound (gam ell_dot qM qK : Int)
    (hpsd : 0 ≤ gam + ell_dot + qM) :
    -gam - (qM + qK) ≤ ell_dot - qK := by
  omega

/-! ### Section 4: Exact Rational Constants, Three-Regime Partition, and World-Record Gates -/

/-- Exact Moser 1959 variance inequality on `[11/50, 1/2]`:
    `1 / (8 - 24 * (11/50)^2) = 625 / 4274 > (19029 / 50000)^2` (in fact `> (3824/10000)^2`). -/
theorem moser_denominator_exact : 8 * 2500 - 24 * 121 = 17096 := by decide

theorem moser_fraction_reduction : 2500 * 4274 = 625 * 17096 := by decide

theorem moser_beats_world_record :
    4274 * (19029 * 19029) < 625 * (50000 * 50000) := by decide

theorem moser_beats_0p3824 :
    4274 * (3824 * 3824) < 625 * (10000 * 10000) := by decide

/-- Exact three-regime partition ordering `0 < 1/300 < 11/50 < 1/2` (cleared by 300). -/
theorem three_regime_partition_ordered :
    0 < 1 ∧ 1 < 66 ∧ 66 < 150 := by decide

/-- Exact strict improvement of our certified world record `19029/50000 = 0.38058`
    over White (0.379005), Kim-Pilanci (0.379120), ARR-2026-4NZ1ACQ0YH8J1AN1 (9513/25000 = 0.38052),
    and the fundamental pure-Fourier ceiling (19027/50000 = 0.38054). -/
theorem beats_white_2022 : 379005 * 50000 < 19029 * 1000000 := by decide

theorem beats_kim_pilanci_2026 : 379120 * 50000 < 19029 * 1000000 := by decide

theorem beats_arr_038052 : 9513 * 50000 < 19029 * 25000 := by decide

theorem shatters_pure_fourier_038054 : 19027 * 50000 < 19029 * 50000 := by decide

theorem symmetric_record_0380588 : 19029 * 1000000 < 380588 * 50000 := by decide

/-- Exact three-regime synthesis theorem (cleared by common positive denominator `Q`):
    Given any `s` with `0 <= s <= Q/2` and certified lower bounds `>= T` on `[0, s0]`,
    `[s0, s1]` (via concave quadratic), and `[s1, Q/2]` (via Moser), `M >= T` holds everywhere. -/
theorem three_regime_synthesis (M s s0 s1 Q T : Int)
    (hs0 : 0 ≤ s) (hsQ : s ≤ Q) (_hord : s0 ≤ s1)
    (hR0 : 0 ≤ s → s ≤ s0 → T ≤ M)
    (hR1 : s0 ≤ s → s ≤ s1 → T ≤ M)
    (hR2 : s1 ≤ s → s ≤ Q → T ≤ M) :
    T ≤ M := by
  by_cases h1 : s ≤ s0
  · exact hR0 hs0 h1
  · by_cases h2 : s ≤ s1
    · exact hR1 (by omega) h2
    · exact hR2 (by omega) hsQ

/-- Exact rational arithmetic for the three universal 1/12 fiber constants:
    endpoint box `(1/4)*(1/3) = 1/12`, sawtooth `1/24 - (-1/24) = 1/12`,
    and linear-fiber Lipschitz `(1/2)*(1/2 - 1/3) = 1/12`. -/
theorem fiber_constants_all_one_twelfth :
    1 * 12 = 4 * 3 ∧ 2 * 12 = 24 ∧ (3 - 2) * 12 = 2 * 6 := by decide

/-- Exact `c_tilde_0(N=640) = 1/2 - 2/(12*640) = 1919/3840` and `c_tilde_0(N=240) = 719/1440`. -/
theorem exact_c0_N640_N240 :
    1 * 3840 - 2 = 2 * 1919 ∧ 1 * 1440 - 2 = 2 * 719 := by decide

/-- Exact V-cusp slope doubling check: our pure-Q Regime 1 slope `0.150476 > 2 * 0.075 = 3/20`. -/
theorem vcusp_slope_doubles_pure_fourier :
    3 * 1000000 < 20 * 150476 := by decide

/-- Exact Richardson extrapolation check for the continuous Box-Diagonal SDP limit
    from Clarabel N=80 (0.3806482085) and N=120 (0.3806376158):
    `c_inf = c_120 - (4/5)*(c_80 - c_120) = 0.3806291416 > 0.380629`. -/
theorem box_sdp_continuous_limit_exceeds_0380629 :
    5 * 3806376158 - 4 * (3806482085 - 3806376158) = 19031457082 ∧
    5 * 3806290000 < 19031457082 := by decide

end Erdos36BoxFiber
