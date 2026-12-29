/-
Erdos Problem #460: Greedy coprime shifts sequence.

For n >= 2, let a_0 = 0 (when includeZero = true), a_1 = 1, and in general let
a_k > a_{k-1} be the least integer < n such that gcd(n - a_k, n - a_i) = 1 for
all earlier selected a_i.

Erdos #460 asks whether sum_{0 < a_i < n} 1 / a_i -> inf as n -> inf.

This zero-import Lean 4.37.1 file formalizes the core structural theorems for
both the original (includeZero = true) and Erdos-Graham (includeZero = false)
variants:
1. `greedyPrefix_le`: every element of `greedyPrefix includeZero n t` is <= t.
2. `mem_greedyPrefix_of_rough`: every rough candidate a in (0, n) is selected
   in both variants.
3. `n_sub_one_mem_selected`: n - 1 is always selected for n >= 2.
4. `prime_gt_half_forces_mem`: every prime p in (n / 2, n) forces n - p to be
   selected in both variants.
5. `selected_true_coprime_to_n`: every a in `selected true n` satisfies
   `Nat.gcd (n - a) n = 1` (and `Nat.gcd a n = 1`).
6. `selected_pairwise_coprime`: distinct elements a, b in `selected includeZero n`
   satisfy `Nat.gcd (n - a) (n - b) = 1`.
7. `selected_true_nodup`: `selected true n` has no duplicate elements.
8. `selected_true_card_le_totient`: for all n >= 2,
   `(selected true n).length <= totient n`.
9. `selected_six` / `selected_six_variant`: kernel-decided sanity tests at n = 6.
-/

/-- Greedy prefix through candidate `t`, returning a list of selected values
in decreasing order of insertion. -/
def greedyPrefix (includeZero : Bool) (n : Nat) : Nat → List Nat
  | 0 => if includeZero then [0] else []
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ (∀ b, b ∈ s → Nat.gcd (n - (t + 1)) (n - b) = 1)
      then (t + 1) :: s
      else s

/-- Positive selected values strictly below `n`. -/
def selected (includeZero : Bool) (n : Nat) : List Nat :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => decide (0 < a ∧ a < n))

/-- A candidate `a` is rough for `n` if no divisor `d` with `2 <= d <= a`
divides `n - a` (equivalently, no prime `p <= a` divides `n - a`). -/
def Rough (n a : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ≤ a → ¬ (d ∣ n - a)

/-- Elementary `IsPrime` predicate (zero imports). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Count of `k` in `[1, n]` coprime to `n`. -/
def totientAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => totientAux n k + (if Nat.gcd (k + 1) n = 1 then 1 else 0)

def totient (n : Nat) : Nat := totientAux n n

/-- Every element in `greedyPrefix includeZero n t` is at most `t`. -/
theorem greedyPrefix_le (includeZero : Bool) (n : Nat) :
    ∀ t b : Nat, b ∈ greedyPrefix includeZero n t → b ≤ t := by
  intro t
  induction t with
  | zero =>
    intro b hb
    cases includeZero <;> simp [greedyPrefix] at hb
    omega
  | succ t ih =>
    intro b hb
    simp only [greedyPrefix] at hb
    split at hb
    · cases List.mem_cons.mp hb with
      | inl h => omega
      | inr h =>
        have := ih b h
        omega
    · have := ih b hb
      omega

/-- Helper: `greedyPrefix` only grows as `t` increases. -/
theorem mem_greedyPrefix_mono (includeZero : Bool) (n : Nat) :
    ∀ {t1 t2 a : Nat}, t1 ≤ t2 →
      a ∈ greedyPrefix includeZero n t1 → a ∈ greedyPrefix includeZero n t2 := by
  intro t1 t2 a hle ha
  induction hle with
  | refl => exact ha
  | step _ ih =>
    simp only [greedyPrefix]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

/-- If `d` divides `n - b` and `n - a` with `b < a < n`, then `d` divides `a - b`. -/
private theorem dvd_sub_of_dvd_n_sub {n a b d : Nat} (hba : b < a) (han : a < n)
    (hda : d ∣ n - a) (hdb : d ∣ n - b) : d ∣ a - b := by
  have heq : (n - b) - (n - a) = a - b := by omega
  rw [← heq]
  exact Nat.dvd_sub hdb hda

/-- Every rough candidate `a` with `0 < a < n` is inserted into `greedyPrefix`
for all `t >= a`, in both variants. -/
theorem mem_greedyPrefix_of_rough (includeZero : Bool) {n a t : Nat}
    (ha : 0 < a) (han : a < n) (hr : Rough n a) (hat : a ≤ t) :
    a ∈ greedyPrefix includeZero n t := by
  have ha_in_a : a ∈ greedyPrefix includeZero n a := by
    cases a with
    | zero => omega
    | succ u =>
      simp only [greedyPrefix]
      have hcond : u + 1 = 1 ∨
          (∀ b, b ∈ greedyPrefix includeZero n u → Nat.gcd (n - (u + 1)) (n - b) = 1) := by
        right
        intro b hb
        have hbu : b ≤ u := greedyPrefix_le includeZero n u b hb
        let g := Nat.gcd (n - (u + 1)) (n - b)
        by_cases hg1 : g = 1
        · exact hg1
        · exfalso
          have hpos : 0 < n - (u + 1) := by omega
          have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.eq_zero_of_gcd_eq_zero_left h0
            omega)
          have hg_ge2 : 2 ≤ g := by omega
          have hda : g ∣ n - (u + 1) := Nat.gcd_dvd_left _ _
          have hdb : g ∣ n - b := Nat.gcd_dvd_right _ _
          have hdiff : g ∣ (u + 1) - b := dvd_sub_of_dvd_n_sub (by omega) han hda hdb
          have hg_le : g ≤ (u + 1) - b := Nat.le_of_dvd (by omega) hdiff
          exact hr g hg_ge2 (by omega) hda
      have hite : (if u + 1 = 1 ∨
            (∀ b, b ∈ greedyPrefix includeZero n u → Nat.gcd (n - (u + 1)) (n - b) = 1)
          then (u + 1) :: greedyPrefix includeZero n u
          else greedyPrefix includeZero n u) =
          (u + 1) :: greedyPrefix includeZero n u := by
        simp only [hcond, ↓reduceIte]
      rw [hite]
      exact List.mem_cons_self
  exact mem_greedyPrefix_mono includeZero n hat ha_in_a

/-- Any rough `a` with `0 < a < n` belongs to `selected includeZero n`. -/
theorem mem_selected_of_rough (includeZero : Bool) {n a : Nat}
    (ha : 0 < a) (han : a < n) (hr : Rough n a) :
    a ∈ selected includeZero n := by
  unfold selected
  apply List.mem_filter.mpr
  refine ⟨mem_greedyPrefix_of_rough includeZero ha han hr (by omega), ?_⟩
  simp [ha, han]

/-- For every `n >= 2`, `n - 1` is always selected in both variants. -/
theorem n_sub_one_mem_selected (includeZero : Bool) {n : Nat} (hn : 2 ≤ n) :
    n - 1 ∈ selected includeZero n := by
  apply mem_selected_of_rough includeZero (by omega) (by omega)
  intro d hd _ hdvd
  have heq : n - (n - 1) = 1 := by omega
  rw [heq] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For every prime `p` with `n / 2 < p < n`, `n - p` is selected in both variants. -/
theorem prime_gt_half_forces_mem (includeZero : Bool) {n p : Nat}
    (hp : IsPrime p) (hlo : n / 2 < p) (hhi : p < n) :
    n - p ∈ selected includeZero n := by
  apply mem_selected_of_rough includeZero (by omega) (by omega)
  intro d hd hdle hdvd
  have heq : n - (n - p) = p := by omega
  rw [heq] at hdvd
  cases hp.2 d hdvd with
  | inl h1 => omega
  | inr hp' => omega

/-- For `includeZero = true`, `0` is always in `greedyPrefix true n t`. -/
private theorem zero_mem_greedyPrefix_true (n : Nat) :
    ∀ t : Nat, 0 ∈ greedyPrefix true n t := by
  intro t
  induction t with
  | zero => simp [greedyPrefix]
  | succ t ih =>
    simp only [greedyPrefix]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

/-- For `n >= 2`, every element `a` in `selected true n` satisfies
`Nat.gcd (n - a) n = 1`. -/
theorem selected_true_coprime_n_sub {n a : Nat} (hn : 2 ≤ n)
    (ha : a ∈ selected true n) : Nat.gcd (n - a) n = 1 := by
  have hmem : a ∈ greedyPrefix true n (n - 1) := (List.mem_filter.mp ha).1
  have haux : ∀ t x : Nat, x ∈ greedyPrefix true n t → x = 0 ∨ Nat.gcd (n - x) n = 1 := by
    intro t
    induction t with
    | zero =>
      intro x hx
      simp [greedyPrefix] at hx
      exact Or.inl hx
    | succ t ih =>
      intro x hx
      simp only [greedyPrefix] at hx
      split at hx
      · rename_i hcond
        cases List.mem_cons.mp hx with
        | inl hxt =>
          subst hxt
          cases hcond with
          | inl ht1 =>
            right
            have : t + 1 = 1 := ht1
            rw [this]
            have hgcd : ∀ m : Nat, 1 ≤ m → Nat.gcd (m - 1) m = 1 := by
              intro m hm
              have hm_eq : m = (m - 1) + 1 := by omega
              calc Nat.gcd (m - 1) m
                  = Nat.gcd (m - 1) ((m - 1) + 1) := by rw [← hm_eq]
                _ = Nat.gcd (m - 1) (1 + (m - 1)) := by rw [Nat.add_comm]
                _ = Nat.gcd (m - 1) 1 := Nat.gcd_add_self_right (m - 1) 1
                _ = 1 := Nat.gcd_one_right _
            exact hgcd n (by omega)
          | inr hall =>
            right
            have h0 := hall 0 (zero_mem_greedyPrefix_true n t)
            simpa using h0
        | inr hxs => exact ih x hxs
      · exact ih x hx
  have hpos : 0 < a := by
    have hf := (List.mem_filter.mp ha).2
    have := of_decide_eq_true hf
    exact this.1
  cases haux (n - 1) a hmem with
  | inl h0 => omega
  | inr hg => exact hg

/-- Equivalence: `gcd (n - a) n = 1` implies `gcd a n = 1` for `a <= n`. -/
private theorem gcd_eq_one_of_gcd_sub_eq_one {n a : Nat} (han : a ≤ n)
    (hg : Nat.gcd (n - a) n = 1) : Nat.gcd a n = 1 := by
  have heq : n = (n - a) + a := by omega
  have h1 : Nat.gcd a n = Nat.gcd a (n - a) := by
    calc Nat.gcd a n
        = Nat.gcd a ((n - a) + a) := by rw [← heq]
      _ = Nat.gcd a (n - a) := Nat.gcd_add_self_right a (n - a)
  have h2 : Nat.gcd (n - a) n = Nat.gcd (n - a) a := by
    have heq2 : n = a + (n - a) := by omega
    calc Nat.gcd (n - a) n
        = Nat.gcd (n - a) (a + (n - a)) := by rw [← heq2]
      _ = Nat.gcd (n - a) a := Nat.gcd_add_self_right (n - a) a
  rw [h1, Nat.gcd_comm a (n - a), ← h2, hg]

/-- For `n >= 2`, every element `a` in `selected true n` satisfies
`Nat.gcd a n = 1`. -/
theorem selected_true_coprime_to_n {n a : Nat} (hn : 2 ≤ n)
    (ha : a ∈ selected true n) : Nat.gcd a n = 1 := by
  have hf := of_decide_eq_true (List.mem_filter.mp ha).2
  exact gcd_eq_one_of_gcd_sub_eq_one (by omega) (selected_true_coprime_n_sub hn ha)

/-- `greedyPrefix` never contains duplicate elements. -/
theorem greedyPrefix_nodup (includeZero : Bool) (n : Nat) :
    ∀ t : Nat, (greedyPrefix includeZero n t).Nodup := by
  intro t
  induction t with
  | zero =>
    cases includeZero <;> simp [greedyPrefix]
  | succ t ih =>
    simp only [greedyPrefix]
    split
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hmem
      have hle := greedyPrefix_le includeZero n t (t + 1) hmem
      omega
    · exact ih

/-- Filtering preserves `Nodup`. -/
private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ L : List α, L.Nodup → (L.filter p).Nodup := by
  intro L hnd
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnd
    simp only [List.filter]
    cases hp : p x with
    | false => exact ih hcons.2
    | true =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hcons.2⟩
      intro hmem
      exact hcons.1 (List.mem_filter.mp hmem).1

/-- `selected includeZero n` has no duplicate elements. -/
theorem selected_nodup (includeZero : Bool) (n : Nat) :
    (selected includeZero n).Nodup :=
  nodup_filter _ _ (greedyPrefix_nodup includeZero n (n - 1))

/-- Every pair of distinct elements `a, b` in `greedyPrefix includeZero n t`
(with `a, b >= 1`) satisfies `Nat.gcd (n - a) (n - b) = 1`, provided `n >= 2`. -/
private theorem greedyPrefix_pairwise_coprime_pos (includeZero : Bool) {n : Nat} (_hn : 2 ≤ n) :
    ∀ t a b : Nat,
      a ∈ greedyPrefix includeZero n t →
      b ∈ greedyPrefix includeZero n t →
      a ≠ b → 1 ≤ a → 1 ≤ b →
      Nat.gcd (n - a) (n - b) = 1 := by
  intro t
  induction t with
  | zero =>
    intro a b ha _ _ h1 _
    have := greedyPrefix_le includeZero n 0 a ha
    omega
  | succ t ih =>
    intro a b ha hb hab ha1 hb1
    simp only [greedyPrefix] at ha hb
    by_cases hcond : (t + 1 = 1 ∨
        (∀ c, c ∈ greedyPrefix includeZero n t → Nat.gcd (n - (t + 1)) (n - c) = 1))
    · simp only [hcond, ↓reduceIte] at ha hb
      cases List.mem_cons.mp ha with
      | inl hat =>
        cases List.mem_cons.mp hb with
        | inl hbt => omega
        | inr hbs =>
          subst hat
          cases hcond with
          | inl ht1 =>
            have hb_le := greedyPrefix_le includeZero n t b hbs
            omega
          | inr hall => exact hall b hbs
      | inr has =>
        cases List.mem_cons.mp hb with
        | inl hbt =>
          subst hbt
          rw [Nat.gcd_comm]
          cases hcond with
          | inl ht1 =>
            have ha_le := greedyPrefix_le includeZero n t a has
            omega
          | inr hall => exact hall a has
        | inr hbs => exact ih a b has hbs hab ha1 hb1
    · simp only [hcond, ↓reduceIte] at ha hb
      exact ih a b ha hb hab ha1 hb1

/-- Distinct elements `a, b` in `selected includeZero n` satisfy
`Nat.gcd (n - a) (n - b) = 1` for all `n >= 2`. -/
theorem selected_pairwise_coprime (includeZero : Bool) {n a b : Nat} (hn : 2 ≤ n)
    (ha : a ∈ selected includeZero n) (hb : b ∈ selected includeZero n) (hab : a ≠ b) :
    Nat.gcd (n - a) (n - b) = 1 := by
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  have ha_pos := (of_decide_eq_true ha'.2).1
  have hb_pos := (of_decide_eq_true hb'.2).1
  exact greedyPrefix_pairwise_coprime_pos includeZero hn (n - 1) a b
    ha'.1 hb'.1 hab (by omega) (by omega)

/-- Counting lemma: any `Nodup` list of elements in `[1, k]` all coprime to `n`
has length at most `totientAux n k`. -/
private theorem length_le_totientAux (n : Nat) :
    ∀ k : Nat, ∀ L : List Nat,
      L.Nodup →
      (∀ x, x ∈ L → 1 ≤ x ∧ x ≤ k ∧ Nat.gcd x n = 1) →
      L.length ≤ totientAux n k := by
  intro k
  induction k with
  | zero =>
    intro L _ hprop
    cases L with
    | nil => simp [totientAux]
    | cons x _ =>
      have := hprop x (by simp)
      omega
  | succ k ih =>
    intro L hnd hprop
    let L' := L.filter (fun x => decide (x ≤ k))
    have hnd' : L'.Nodup := nodup_filter _ L hnd
    have hprop' : ∀ x, x ∈ L' → 1 ≤ x ∧ x ≤ k ∧ Nat.gcd x n = 1 := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hp := hprop x hx'.1
      have hle := of_decide_eq_true hx'.2
      exact ⟨hp.1, hle, hp.2.2⟩
    have hlen' : L'.length ≤ totientAux n k := ih L' hnd' hprop'
    by_cases hmem : k + 1 ∈ L
    · have hcop : Nat.gcd (k + 1) n = 1 := (hprop (k + 1) hmem).2.2
      have hlen_split : L.length ≤ L'.length + 1 := by
        have hsub : ∀ xs : List Nat, xs.Nodup → (∀ x, x ∈ xs → x ≤ k + 1) →
            xs.length ≤ (xs.filter (fun x => decide (x ≤ k))).length + 1 := by
          intro xs hxs hle
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            have hcons := List.nodup_cons.mp hxs
            have hy_le : y ≤ k + 1 := hle y (by simp)
            have hys_le : ∀ x, x ∈ ys → x ≤ k + 1 := fun x hx => hle x (by simp [hx])
            by_cases hyk : y ≤ k
            · have hf : (y :: ys).filter (fun x => decide (x ≤ k)) =
                  y :: ys.filter (fun x => decide (x ≤ k)) := by
                simp [hyk]
              rw [hf]
              have := ihy hcons.2 hys_le
              simp only [List.length_cons]
              omega
            · have hyeq : y = k + 1 := by omega
              have hf : (y :: ys).filter (fun x => decide (x ≤ k)) =
                  ys.filter (fun x => decide (x ≤ k)) := by
                simp [hyk]
              rw [hf]
              have heq_ys : ys.filter (fun x => decide (x ≤ k)) = ys := by
                apply List.filter_eq_self.mpr
                intro x hx
                have hx_le := hys_le x hx
                have hx_ne : x ≠ k + 1 := fun h => hcons.1 (hyeq ▸ h ▸ hx)
                simp only [decide_eq_true_eq]
                omega
              rw [heq_ys]
              simp only [List.length_cons]
              omega
        exact hsub L hnd (fun x hx => (hprop x hx).2.1)
      simp only [totientAux, hcop, ↓reduceIte]
      omega
    · have heq_L : L' = L := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hp := hprop x hx
        have hne : x ≠ k + 1 := fun h => hmem (h ▸ hx)
        simp only [decide_eq_true_eq]
        omega
      simp only [totientAux]
      rw [← heq_L]
      omega

/-- Cardinality bound: for all `n >= 2`, `(selected true n).length <= totient n`. -/
theorem selected_true_card_le_totient {n : Nat} (hn : 2 ≤ n) :
    (selected true n).length ≤ totient n := by
  unfold totient
  apply length_le_totientAux n n (selected true n) (selected_nodup true n)
  intro x hx
  have hf := of_decide_eq_true (List.mem_filter.mp hx).2
  exact ⟨by omega, by omega, selected_true_coprime_to_n hn hx⟩

/-- Sanity test: at `n = 6`, testing against zero selects `[5, 1]`. -/
theorem selected_six : selected true 6 = [5, 1] := by rfl

/-- Sanity test: at `n = 6`, omitting the zero test selects `[5, 3, 2, 1]`. -/
theorem selected_six_variant : selected false 6 = [5, 3, 2, 1] := by rfl
