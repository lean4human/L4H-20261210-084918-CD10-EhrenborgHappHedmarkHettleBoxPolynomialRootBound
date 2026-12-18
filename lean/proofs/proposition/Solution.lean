import Mathlib
import Target

open scoped BigOperators

private lemma l4hBoxPolynomial_zero_left (n : ℕ) :
    l4hBoxPolynomial 0 n = 1 := by
  classical
  unfold l4hBoxPolynomial
  have h : (Finset.univ.filter (fun parts : Fin 0 → Fin (n + 1) => Antitone parts)) =
      {Fin.elim0} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Fin.elim0 i
    · intro _ i
      exact Fin.elim0 i
  rw [h, Finset.sum_singleton]
  simp

private lemma l4hBoxPolynomial_zero_right (m : ℕ) :
    l4hBoxPolynomial m 0 = Polynomial.X ^ m := by
  classical
  unfold l4hBoxPolynomial
  have h : (Finset.univ.filter (fun parts : Fin m → Fin 1 => Antitone parts)) =
      {fun _ => 0} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Subsingleton.elim (f i) 0
    · intro hf
      rw [hf]
      exact antitone_const
  rw [h, Finset.sum_singleton]
  simp

private lemma l4hBoxPolynomial_succ_succ (m n : ℕ) :
    l4hBoxPolynomial (m + 1) (n + 1) =
      Polynomial.X * l4hBoxPolynomial m (n + 1) +
        (l4hBoxPolynomial (m + 1) n).comp (Polynomial.X + 1) := by
  classical
  unfold l4hBoxPolynomial
  set S := Finset.univ.filter (fun parts : Fin (m + 1) → Fin (n + 2) => Antitone parts)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun parts => parts (Fin.last m) = 0)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun parts _ => fun i : Fin m => parts i.castSucc) ?_ ?_ ?_ ?_
    · intro parts hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro i j hij
      exact hp.1 (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro p1 hp1 p2 hp2 hEq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [hp1.2, hp2.2]
      · intro j
        exact congrFun hEq j
    · intro parts' hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      refine ⟨Fin.snoc parts' 0, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp⟩
        intro i j
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro _
          simp
        · intro k hij
          exfalso
          exact not_lt_of_ge hij (Fin.castSucc_lt_last k)
        · intro k _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact Fin.zero_le _
        · intro k l hij
          simp only [Fin.snoc_castSucc]
          exact hp' (Fin.castSucc_le_castSucc_iff.mp hij)
      · funext j
        simp
    · intro parts hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Fin.prod_univ_castSucc, hp.2]
      simp [mul_comm]
  · rw [Polynomial.sum_comp]
    refine Finset.sum_bij
      (fun parts hp => fun i : Fin (m + 1) =>
        (parts i).pred (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          intro h0
          apply hp.2
          have hle : parts (Fin.last m) ≤ parts i := hp.1 (Fin.le_last i)
          rw [h0] at hle
          exact le_antisymm hle (Fin.zero_le _)))
      ?_ ?_ ?_ ?_
    · intro parts hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro i j hij
      have h1 : parts j ≤ parts i := hp.1 hij
      exact Fin.pred_le_pred_iff.mpr h1
    · intro p1 hp1 p2 hp2 hEq
      funext i
      apply Fin.ext
      have hi := congrArg (fun g => (g i).val) hEq
      simp only [Fin.val_pred] at hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have hpos1 : 0 < (p1 i).val := by
        have hle : p1 (Fin.last m) ≤ p1 i := hp1.1 (Fin.le_last i)
        have hne : (p1 (Fin.last m)).val ≠ 0 := fun h => hp1.2 (Fin.ext h)
        omega
      have hpos2 : 0 < (p2 i).val := by
        have hle : p2 (Fin.last m) ≤ p2 i := hp2.1 (Fin.le_last i)
        have hne : (p2 (Fin.last m)).val ≠ 0 := fun h => hp2.2 (Fin.ext h)
        omega
      omega
    · intro parts' hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      refine ⟨fun i => (parts' i).succ, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Fin.succ_ne_zero _⟩
        intro i j hij
        exact Fin.succ_le_succ_iff.mpr (hp' hij)
      · funext i
        simp
    · intro parts hp
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl ?_
      intro i _
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hne : parts i ≠ 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h0
        apply hp.2
        have hle : parts (Fin.last m) ≤ parts i := hp.1 (Fin.le_last i)
        rw [h0] at hle
        exact le_antisymm hle (Fin.zero_le _)
      have hval : (parts i).val = ((parts i).pred hne).val + 1 := by
        simp [Fin.val_pred]
        have : 0 < (parts i).val := Fin.pos_of_ne_zero hne
        omega
      rw [hval]
      push_cast
      rw [map_add, map_one]
      ring

private noncomputable def boxFwdDiff (p : Polynomial ℝ) : Polynomial ℝ :=
  p.comp (Polynomial.X + 1) - p

private noncomputable def boxCenDiff (p : Polynomial ℝ) : Polynomial ℝ :=
  p.comp (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) -
    p.comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ))

private noncomputable def boxCenDiffC (p : Polynomial ℂ) : Polynomial ℂ :=
  p.comp (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) -
    p.comp (Polynomial.X - Polynomial.C (1 / 2 : ℂ))

private lemma boxFwdDiff_add (p q : Polynomial ℝ) :
    boxFwdDiff (p + q) = boxFwdDiff p + boxFwdDiff q := by
  simp only [boxFwdDiff, Polynomial.add_comp]
  ring

private lemma boxFwdDiff_smul (c : ℝ) (p : Polynomial ℝ) :
    boxFwdDiff (c • p) = c • boxFwdDiff p := by
  simp only [boxFwdDiff, Polynomial.smul_comp, smul_sub]

private lemma boxFwdDiff_C (c : ℝ) : boxFwdDiff (Polynomial.C c) = 0 := by
  simp [boxFwdDiff]

private lemma boxFwdDiff_comp_add_C (p : Polynomial ℝ) (a : ℝ) :
    boxFwdDiff (p.comp (Polynomial.X + Polynomial.C a)) =
      (boxFwdDiff p).comp (Polynomial.X + Polynomial.C a) := by
  simp only [boxFwdDiff, Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
  have h : Polynomial.X + 1 + Polynomial.C a = Polynomial.X + Polynomial.C a + 1 := by ring
  rw [h]

private lemma boxFwdDiff_X_mul (p : Polynomial ℝ) :
    boxFwdDiff (Polynomial.X * p) = Polynomial.X * boxFwdDiff p + p.comp (Polynomial.X + 1) := by
  simp only [boxFwdDiff, Polynomial.mul_comp, Polynomial.X_comp]
  ring

private lemma boxFwdDiff_iterate_X_mul (n : ℕ) (p : Polynomial ℝ) :
    boxFwdDiff^[n + 1] (Polynomial.X * p) =
      Polynomial.X * boxFwdDiff^[n + 1] p +
        ((n + 1 : ℕ) : ℝ) • (boxFwdDiff^[n] p).comp (Polynomial.X + 1) := by
  induction n with
  | zero =>
    simp [boxFwdDiff_X_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply' boxFwdDiff (n + 1) (Polynomial.X * p), ih,
      boxFwdDiff_add, boxFwdDiff_X_mul, boxFwdDiff_smul]
    have h1 : boxFwdDiff ((boxFwdDiff^[n] p).comp (Polynomial.X + 1)) =
        (boxFwdDiff^[n + 1] p).comp (Polynomial.X + 1) := by
      have hC : (1 : Polynomial ℝ) = Polynomial.C (1 : ℝ) := by simp
      rw [hC, boxFwdDiff_comp_add_C, ← Function.iterate_succ_apply' boxFwdDiff n p]
    rw [h1, ← Function.iterate_succ_apply' boxFwdDiff (n + 1) p]
    have h2 : ((n + 1 + 1 : ℕ) : ℝ) • (boxFwdDiff^[n + 1] p).comp (Polynomial.X + 1) =
        (boxFwdDiff^[n + 1] p).comp (Polynomial.X + 1) +
          ((n + 1 : ℕ) : ℝ) • (boxFwdDiff^[n + 1] p).comp (Polynomial.X + 1) := by
      rw [Nat.cast_succ, add_smul, one_smul, add_comm]
    rw [h2]
    ring

private lemma boxFwdDiff_iterate_X_pow_self (n : ℕ) :
    boxFwdDiff^[n] (Polynomial.X ^ n) = Polynomial.C (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (Polynomial.X : Polynomial ℝ) ^ (n + 1) = Polynomial.X * Polynomial.X ^ n := by
      ring
    rw [hpow, boxFwdDiff_iterate_X_mul, Function.iterate_succ_apply', ih, boxFwdDiff_C]
    simp [Nat.factorial_succ, Polynomial.smul_eq_C_mul, mul_comm]

private noncomputable def diffBoxReal (m n : ℕ) : Polynomial ℝ :=
  ((n.factorial : ℝ)⁻¹) • boxFwdDiff^[n] (Polynomial.X ^ (m + n))

private lemma diffBoxReal_zero_left (n : ℕ) : diffBoxReal 0 n = 1 := by
  unfold diffBoxReal
  rw [zero_add, boxFwdDiff_iterate_X_pow_self, Polynomial.smul_eq_C_mul, ← map_mul]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_cancel₀ hne, map_one]

private lemma diffBoxReal_zero_right (m : ℕ) : diffBoxReal m 0 = Polynomial.X ^ m := by
  simp [diffBoxReal]

private lemma diffBoxReal_succ_succ (m n : ℕ) :
    diffBoxReal (m + 1) (n + 1) =
      Polynomial.X * diffBoxReal m (n + 1) +
        (diffBoxReal (m + 1) n).comp (Polynomial.X + 1) := by
  unfold diffBoxReal
  have hpow : (Polynomial.X : Polynomial ℝ) ^ (m + 1 + (n + 1)) =
      Polynomial.X * Polynomial.X ^ (m + (n + 1)) := by
    have : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by omega
    rw [this, pow_succ']
  rw [hpow, boxFwdDiff_iterate_X_mul, smul_add, mul_smul_comm]
  congr 1
  rw [Polynomial.smul_comp, smul_smul]
  have h1 : m + (n + 1) = m + 1 + n := by omega
  rw [h1]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : ((n + 1).factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((n + 1 : ℕ) : ℝ)⁻¹,
      mul_assoc, inv_mul_cancel₀ hne, mul_one]
  rw [hfac]

private lemma l4hBoxPolynomial_eq_map_diffBoxReal (m n : ℕ) :
    l4hBoxPolynomial m n = (diffBoxReal m n).map (algebraMap ℝ ℂ) := by
  induction hn : m + n generalizing m n with
  | zero =>
    have hm : m = 0 := by omega
    have hnz : n = 0 := by omega
    subst hm; subst hnz
    rw [l4hBoxPolynomial_zero_left, diffBoxReal_zero_left, Polynomial.map_one]
  | succ k ih =>
    cases m with
    | zero =>
      rw [l4hBoxPolynomial_zero_left, diffBoxReal_zero_left, Polynomial.map_one]
    | succ m =>
      cases n with
      | zero =>
        rw [l4hBoxPolynomial_zero_right, diffBoxReal_zero_right]
        simp
      | succ n =>
        rw [l4hBoxPolynomial_succ_succ, diffBoxReal_succ_succ,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_comp]
        rw [ih m (n + 1) (by omega), ih (m + 1) n (by omega)]
        simp

private lemma boxCenDiff_eq_boxFwdDiff_comp (p : Polynomial ℝ) :
    boxCenDiff p = (boxFwdDiff p).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
  simp only [boxCenDiff, boxFwdDiff, Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp]
  have h : Polynomial.X - Polynomial.C (1 / 2 : ℝ) + 1 =
      Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
    have h1 : (1 : Polynomial ℝ) = Polynomial.C (1 : ℝ) := by simp
    rw [h1]
    have h2 : Polynomial.X - Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 : ℝ) =
        Polynomial.X + Polynomial.C (1 - 1 / 2 : ℝ) := by
      rw [map_sub]
      ring
    rw [h2]
    norm_num
  rw [h]

private lemma boxCenDiff_iterate_eq_boxFwdDiff_iterate_comp (n : ℕ) (p : Polynomial ℝ) :
    boxCenDiff^[n] p = (boxFwdDiff^[n] p).comp (Polynomial.X - Polynomial.C ((n : ℝ) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, boxCenDiff_eq_boxFwdDiff_comp]
    have hsub : Polynomial.X - Polynomial.C ((n : ℝ) / 2) =
        Polynomial.X + Polynomial.C (-((n : ℝ) / 2)) := by
      rw [map_neg]
      ring
    rw [hsub, boxFwdDiff_comp_add_C, Polynomial.comp_assoc]
    congr 1
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hC : Polynomial.X - Polynomial.C (1 / 2 : ℝ) + Polynomial.C (-((n : ℝ) / 2)) =
        Polynomial.X - Polynomial.C (((n + 1 : ℕ) : ℝ) / 2) := by
      push_cast
      rw [add_div, map_add, map_neg]
      ring
    rw [hC]

private lemma boxCenDiff_map_C (p : Polynomial ℝ) :
    (boxCenDiff p).map (algebraMap ℝ ℂ) = boxCenDiffC (p.map (algebraMap ℝ ℂ)) := by
  simp only [boxCenDiff, boxCenDiffC, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C]
  congr 2 <;> norm_num

private lemma boxCenDiff_X_pow_coeff (k j : ℕ) :
    (boxCenDiff (Polynomial.X ^ k)).coeff j =
      if j ≤ k then
        (k.choose j : ℝ) * ((1 / 2 : ℝ) ^ (k - j) - (-1 / 2 : ℝ) ^ (k - j))
      else 0 := by
  have h1 : boxCenDiff (Polynomial.X ^ k) =
      (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ k -
        (Polynomial.X + Polynomial.C (-1 / 2 : ℝ)) ^ k := by
    simp only [boxCenDiff, Polynomial.pow_comp, Polynomial.X_comp]
    have hneg : Polynomial.X - Polynomial.C (1 / 2 : ℝ) =
        Polynomial.X + Polynomial.C (-1 / 2 : ℝ) := by
      rw [neg_div, map_neg]
      ring
    rw [hneg]
  rw [h1, Polynomial.coeff_sub, add_pow, add_pow, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ (c : ℝ) (i : ℕ),
      (Polynomial.X ^ i * Polynomial.C c ^ (k - i) * (k.choose i : Polynomial ℝ)).coeff j =
        if i = j then (k.choose i : ℝ) * c ^ (k - i) else 0 := by
    intro c i
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  simp_rw [hterm]
  split_ifs with hjk
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) j,
      Finset.sum_ite_eq' (Finset.range (k + 1)) j]
    simp only [hmem, ↓reduceIte]
    ring
  · have hnot : j ∉ Finset.range (k + 1) := by
      simp only [Finset.mem_range, not_lt]
      omega
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) j,
      Finset.sum_ite_eq' (Finset.range (k + 1)) j]
    simp only [hnot, ↓reduceIte, sub_self]

private lemma boxCenDiff_coeff_sum (p : Polynomial ℝ) (k j : ℕ)
    (hdeg : ∀ i > k, p.coeff i = 0) :
    (boxCenDiff p).coeff j =
      ∑ i ∈ Finset.range (k + 1), p.coeff i * (boxCenDiff (Polynomial.X ^ i)).coeff j := by
  have hp : p = ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ k
    · have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      rw [Finset.sum_ite_eq (Finset.range (k + 1)) m]
      simp only [hmem, ↓reduceIte]
    · have hnot : m ∉ Finset.range (k + 1) := by
        simp only [Finset.mem_range, not_lt]
        omega
      rw [Finset.sum_ite_eq (Finset.range (k + 1)) m]
      simp only [hnot, ↓reduceIte]
      exact hdeg m (by omega)
  have hlin : boxCenDiff (∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i) =
      ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * boxCenDiff (Polynomial.X ^ i) := by
    simp only [boxCenDiff, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  conv_lhs => rw [hp, hlin]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Polynomial.coeff_C_mul]

private lemma boxCenDiff_coeff_gt (p : Polynomial ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ i > k, p.coeff i = 0) :
    ∀ j > k - 1, (boxCenDiff p).coeff j = 0 := by
  intro j hj
  rw [boxCenDiff_coeff_sum p k j hdeg]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [boxCenDiff_X_pow_coeff]
  split_ifs with hji
  · have hij : i = j := by omega
    subst hij
    simp
  · ring

private lemma boxCenDiff_coeff_top (p : Polynomial ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ i > k, p.coeff i = 0) :
    (boxCenDiff p).coeff (k - 1) = (k : ℝ) * p.coeff k := by
  rw [boxCenDiff_coeff_sum p k (k - 1) hdeg, Finset.sum_range_succ]
  have hprev : ∑ i ∈ Finset.range k,
      p.coeff i * (boxCenDiff (Polynomial.X ^ i)).coeff (k - 1) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [boxCenDiff_X_pow_coeff]
    split_ifs with hji
    · have hij : i = k - 1 := by omega
      subst hij
      simp
    · ring
  rw [hprev, zero_add, boxCenDiff_X_pow_coeff]
  have hle : k - 1 ≤ k := Nat.sub_le k 1
  simp only [hle, ↓reduceIte]
  have hsub : k - (k - 1) = 1 := by omega
  rw [hsub, Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right]
  ring

private lemma boxCenDiff_coeff_sub2 (p : Polynomial ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ i > k, p.coeff i = 0) :
    (boxCenDiff p).coeff (k - 2) = ((k - 1 : ℕ) : ℝ) * p.coeff (k - 1) := by
  rw [boxCenDiff_coeff_sum p k (k - 2) hdeg]
  have hrange : k + 1 = (k - 1) + 2 := by omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
  have hprev : ∑ i ∈ Finset.range (k - 1),
      p.coeff i * (boxCenDiff (Polynomial.X ^ i)).coeff (k - 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [boxCenDiff_X_pow_coeff]
    split_ifs with hji
    · have hij : i = k - 2 := by omega
      subst hij
      simp
    · ring
  rw [hprev, zero_add]
  have hk1 : (k - 1) + 1 = k := by omega
  rw [hk1]
  have hterm_k : (boxCenDiff (Polynomial.X ^ k)).coeff (k - 2) = 0 := by
    rw [boxCenDiff_X_pow_coeff]
    have hle : k - 2 ≤ k := Nat.sub_le k 2
    simp only [hle, ↓reduceIte]
    have hsub : k - (k - 2) = 2 := by omega
    rw [hsub]
    ring
  rw [hterm_k, mul_zero, add_zero, boxCenDiff_X_pow_coeff]
  have hle : k - 2 ≤ k - 1 := by omega
  simp only [hle, ↓reduceIte]
  have hsub : (k - 1) - (k - 2) = 1 := by omega
  rw [hsub, Nat.choose_symm_of_eq_add (by omega : k - 1 = (k - 2) + 1), Nat.choose_one_right]
  ring

private lemma boxCenDiff_coeff_sub3 (p : Polynomial ℝ) (k : ℕ) (hk : 3 ≤ k)
    (hdeg : ∀ i > k, p.coeff i = 0) :
    (boxCenDiff p).coeff (k - 3) =
      ((k - 2 : ℕ) : ℝ) * p.coeff (k - 2) +
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) / 24) * p.coeff k := by
  rw [boxCenDiff_coeff_sum p k (k - 3) hdeg]
  have hrange : k + 1 = (k - 2) + 3 := by omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hprev : ∑ i ∈ Finset.range (k - 2),
      p.coeff i * (boxCenDiff (Polynomial.X ^ i)).coeff (k - 3) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [boxCenDiff_X_pow_coeff]
    split_ifs with hji
    · have hij : i = k - 3 := by omega
      subst hij
      simp
    · ring
  rw [hprev, zero_add]
  have h1 : (k - 2) + 1 = k - 1 := by omega
  have h2 : (k - 2) + 2 = k := by omega
  rw [h1, h2]
  have hterm_k1 : (boxCenDiff (Polynomial.X ^ (k - 1))).coeff (k - 3) = 0 := by
    rw [boxCenDiff_X_pow_coeff]
    have hle : k - 3 ≤ k - 1 := by omega
    simp only [hle, ↓reduceIte]
    have hsub : (k - 1) - (k - 3) = 2 := by omega
    rw [hsub]
    ring
  rw [hterm_k1, mul_zero, add_zero]
  have hterm_k2 : (boxCenDiff (Polynomial.X ^ (k - 2))).coeff (k - 3) = ((k - 2 : ℕ) : ℝ) := by
    rw [boxCenDiff_X_pow_coeff]
    have hle : k - 3 ≤ k - 2 := by omega
    simp only [hle, ↓reduceIte]
    have hsub : (k - 2) - (k - 3) = 1 := by omega
    rw [hsub, Nat.choose_symm_of_eq_add (by omega : k - 2 = (k - 3) + 1), Nat.choose_one_right]
    ring
  have hterm_k : (boxCenDiff (Polynomial.X ^ k)).coeff (k - 3) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) / 24 := by
    rw [boxCenDiff_X_pow_coeff]
    have hle : k - 3 ≤ k := Nat.sub_le k 3
    simp only [hle, ↓reduceIte]
    have hsub : k - (k - 3) = 3 := by omega
    rw [hsub, Nat.choose_symm_of_eq_add (by omega : k = (k - 3) + 3)]
    have hch : (k.choose 3 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) / 6 := by
      have hnat : k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
        have hdf := Nat.descFactorial_eq_factorial_mul_choose k 3
        have h3 : (3 : ℕ).factorial = 6 := by decide
        rw [h3] at hdf
        have hdesc : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
          simp [Nat.descFactorial_succ, mul_assoc]
          ring
        linarith
      have hcast : (k.choose 3 : ℝ) * 6 = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hch]
    ring
  rw [hterm_k2, hterm_k]
  ring

private lemma boxCenDiff_iterate_X_pow_props (n : ℕ) :
    ∀ d : ℕ, n ≤ d →
      (∀ j > d - n, (boxCenDiff^[n] (Polynomial.X ^ d)).coeff j = 0) ∧
      (boxCenDiff^[n] (Polynomial.X ^ d)).coeff (d - n) = (d.descFactorial n : ℝ) ∧
      (1 ≤ d - n → (boxCenDiff^[n] (Polynomial.X ^ d)).coeff (d - n - 1) = 0) ∧
      (2 ≤ d - n →
        (boxCenDiff^[n] (Polynomial.X ^ d)).coeff (d - n - 2) =
          (n : ℝ) / 24 * (d.descFactorial (n + 2) : ℝ)) := by
  induction n with
  | zero =>
    intro d _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at hj ⊢
      rw [Polynomial.coeff_X_pow]
      have hne : j ≠ d := by omega
      simp [hne]
    · simp
    · intro h1
      simp only [Function.iterate_zero_apply, Nat.sub_zero]
      rw [Polynomial.coeff_X_pow]
      have hne : d - 1 ≠ d := by omega
      simp [hne]
    · intro h2
      simp only [Function.iterate_zero_apply, Nat.sub_zero, Nat.cast_zero, zero_div, zero_mul]
      rw [Polynomial.coeff_X_pow]
      have hne : d - 2 ≠ d := by omega
      simp [hne]
  | succ n ih =>
    intro d hnd
    have hnd' : n ≤ d := by omega
    obtain ⟨hdeg, htop, hsub1, hsub2⟩ := ih d hnd'
    set k := d - n
    have hk1 : 1 ≤ k := by omega
    have hkn : d - (n + 1) = k - 1 := by omega
    rw [hkn]
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact boxCenDiff_coeff_gt _ k hk1 hdeg
    · rw [boxCenDiff_coeff_top _ k hk1 hdeg, htop]
      rw [Nat.descFactorial_succ, Nat.cast_mul]
    · intro h1
      have hk2 : 2 ≤ k := by omega
      have hsub_eq : k - 1 - 1 = k - 2 := by omega
      rw [hsub_eq, boxCenDiff_coeff_sub2 _ k hk2 hdeg, hsub1 (by omega), mul_zero]
    · intro h2
      have hk3 : 3 ≤ k := by omega
      have hsub_eq : k - 1 - 2 = k - 3 := by omega
      rw [hsub_eq, boxCenDiff_coeff_sub3 _ k hk3 hdeg, hsub2 (by omega), htop]
      have hdf1 : d.descFactorial (n + 3) = (k - 2) * d.descFactorial (n + 2) := by
        rw [Nat.descFactorial_succ]
        have : d - (n + 2) = k - 2 := by omega
        rw [this]
      have hdf2 : d.descFactorial (n + 2) = (k - 1) * (k * d.descFactorial n) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have ha : d - (n + 1) = k - 1 := by omega
        rw [ha]
      have hc1 : (d.descFactorial (n + 3) : ℝ) =
          ((k - 2 : ℕ) : ℝ) * (d.descFactorial (n + 2) : ℝ) := by
        exact_mod_cast hdf1
      have hc2 : (d.descFactorial (n + 2) : ℝ) =
          ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * (d.descFactorial n : ℝ)) := by
        exact_mod_cast hdf2
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hcast]
      nlinarith

private lemma multiset_prod_lt_of_nonempty {α : Type*} (s : Multiset α) (hs : s ≠ 0)
    (f g : α → ℝ) (h0 : ∀ x ∈ s, 0 ≤ f x) (hlt : ∀ x ∈ s, f x < g x) :
    (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Multiset.mem_cons_self a t)
    have halt : f a < g a := hlt a (Multiset.mem_cons_self a t)
    have hgpos : 0 < g a := lt_of_le_of_lt ha0 halt
    by_cases ht : t = 0
    · subst ht
      simpa using halt
    · have ht0 : ∀ x ∈ t, 0 ≤ f x := fun x hx => h0 x (Multiset.mem_cons_of_mem hx)
      have htlt : ∀ x ∈ t, f x < g x := fun x hx => hlt x (Multiset.mem_cons_of_mem hx)
      have hprod_lt : (t.map f).prod < (t.map g).prod := ih ht ht0 htlt
      have hprod_f0 : 0 ≤ (t.map f).prod := Multiset.prod_nonneg (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact ht0 x hx)
      calc
        f a * (t.map f).prod ≤ g a * (t.map f).prod :=
          mul_le_mul_of_nonneg_right (le_of_lt halt) hprod_f0
        _ < g a * (t.map g).prod :=
          mul_lt_mul_of_pos_left hprod_lt hgpos

private lemma boxCenDiffC_root_re_zero (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree)
    (hroots : ∀ r ∈ p.roots, r.re = 0) :
    ∀ w : ℂ, (boxCenDiffC p).eval w = 0 → w.re = 0 := by
  intro w hw
  by_contra hre
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp
    omega
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm
  have hnonempty : p.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hpeq : p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    Polynomial.Splits.eq_prod_roots hsplit
  have heval : ∀ z : ℂ, Complex.normSq (p.eval z) =
      Complex.normSq p.leadingCoeff * (p.roots.map (fun r => Complex.normSq (z - r))).prod := by
    intro z
    conv_lhs => rw [hpeq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 1
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro r _
    simp
  have hlc : 0 < Complex.normSq p.leadingCoeff :=
    Complex.normSq_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hdiff : ∀ r ∈ p.roots,
      Complex.normSq (w + 1 / 2 - r) - Complex.normSq (w - 1 / 2 - r) = 2 * w.re := by
    intro r hr
    have hrr : r.re = 0 := hroots r hr
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
      Complex.one_im, hrr]
    ring
  have hzero : p.eval (w + 1 / 2) = p.eval (w - 1 / 2) := by
    have h1 : (boxCenDiffC p).eval w = p.eval (w + 1 / 2) - p.eval (w - 1 / 2) := by
      simp [boxCenDiffC, Polynomial.eval_comp]
    rw [h1] at hw
    exact sub_eq_zero.mp hw
  have hnsEq : Complex.normSq (p.eval (w + 1 / 2)) = Complex.normSq (p.eval (w - 1 / 2)) :=
    congrArg Complex.normSq hzero
  rw [heval, heval] at hnsEq
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · have hprod := multiset_prod_lt_of_nonempty p.roots hnonempty
      (fun r => Complex.normSq (w + 1 / 2 - r))
      (fun r => Complex.normSq (w - 1 / 2 - r))
      (fun r _ => Complex.normSq_nonneg _)
      (fun r hr => by linarith [hdiff r hr])
    linarith [mul_lt_mul_of_pos_left hprod hlc]
  · have hprod := multiset_prod_lt_of_nonempty p.roots hnonempty
      (fun r => Complex.normSq (w - 1 / 2 - r))
      (fun r => Complex.normSq (w + 1 / 2 - r))
      (fun r _ => Complex.normSq_nonneg _)
      (fun r hr => by linarith [hdiff r hr])
    linarith [mul_lt_mul_of_pos_left hprod hlc]

private lemma boxCenDiff_iterate_X_pow_roots_re_zero (m n : ℕ) (hm : 1 ≤ m) :
    ∀ k ≤ n, ∀ r ∈ ((boxCenDiff^[k] (Polynomial.X ^ (m + n))).map (algebraMap ℝ ℂ)).roots,
      r.re = 0 := by
  intro k hk
  induction k with
  | zero =>
    intro r hr
    simp only [Function.iterate_zero_apply, Polynomial.map_pow, Polynomial.map_X] at hr
    have hpow : (Polynomial.X : Polynomial ℂ) ^ (m + n) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    rw [Polynomial.mem_roots hpow, Polynomial.IsRoot.def, Polynomial.eval_pow,
      Polynomial.eval_X] at hr
    have hr0 : r = 0 := eq_zero_of_pow_eq_zero hr
    simp [hr0]
  | succ k ih =>
    intro r hr
    have hk' : k ≤ n := by omega
    have hprev := ih hk'
    set pR := boxCenDiff^[k] (Polynomial.X ^ (m + n))
    set pC := pR.map (algebraMap ℝ ℂ)
    have hnext : (boxCenDiff^[k + 1] (Polynomial.X ^ (m + n))).map (algebraMap ℝ ℂ) =
        boxCenDiffC pC := by
      rw [Function.iterate_succ_apply', boxCenDiff_map_C]
    rw [hnext] at hr
    have hprops := boxCenDiff_iterate_X_pow_props k (m + n) (by omega)
    have hdeg_pR : pR.natDegree = m + n - k := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        exact hprops.1 j hj
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hprops.2.1]
        exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hdeg_pC : pC.natDegree = m + n - k := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg_pR]
    have hdeg1 : 1 ≤ pC.natDegree := by omega
    have hne : boxCenDiffC pC ≠ 0 := by
      intro h0
      rw [h0, Polynomial.roots_zero] at hr
      exact Multiset.notMem_zero r hr
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def] at hr
    exact boxCenDiffC_root_re_zero pC hdeg1 hprev r hr

private lemma prod_X_sub_C_coeffs (s : Multiset ℂ) :
    (∀ j > s.card, ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff j = 0) ∧
    ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff s.card = 1 ∧
    (∀ k, s.card = k + 1 →
      ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k = -s.sum) ∧
    (∀ k, s.card = k + 2 →
      2 * ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k =
        s.sum ^ 2 - (s.map (fun r => r ^ 2)).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero] at hj ⊢
      rw [Polynomial.coeff_one]
      have hne : j ≠ 0 := by omega
      simp [hne]
    · simp
    · intro k hk
      simp at hk
    · intro k hk
      simp at hk
  | cons a t ih =>
    obtain ⟨hgt, htop, h1, h2⟩ := ih
    set P := (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hcons : ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod =
        (Polynomial.X - Polynomial.C a) * P := by
      simp [P]
    rw [hcons]
    have hcoeff : ∀ j, ((Polynomial.X - Polynomial.C a) * P).coeff j =
        (if j = 0 then 0 else P.coeff (j - 1)) - a * P.coeff j := by
      intro j
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j => simp [Polynomial.coeff_X_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [Multiset.card_cons] at hj
      rw [hcoeff]
      have hne : j ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [hgt (j - 1) (by omega), hgt j (by omega)]
      ring
    · simp only [Multiset.card_cons]
      rw [hcoeff]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [htop, hgt (t.card + 1) (by omega)]
      ring
    · intro k hk
      simp only [Multiset.card_cons] at hk
      have htk : t.card = k := by omega
      rw [hcoeff, Multiset.sum_cons]
      cases k with
      | zero =>
        simp only [↓reduceIte]
        rw [← htk, htop]
        have ht0 : t = 0 := Multiset.card_eq_zero.mp htk
        subst ht0
        simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [h1 k htk, ← htk, htop]
        ring
    · intro k hk
      simp only [Multiset.card_cons] at hk
      have htk : t.card = k + 1 := by omega
      rw [hcoeff, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      cases k with
      | zero =>
        simp only [↓reduceIte]
        rw [h1 0 htk]
        have hcard1 : t.card = 1 := htk
        obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hcard1
        simp
        ring
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [h1 (k + 1) htk]
        have h2k := h2 k htk
        linear_combination h2k

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro m n hm hn z hz
  rw [l4hBoxPolynomial_eq_map_diffBoxReal] at hz
  have hQeq : (diffBoxReal m n).comp (Polynomial.X - Polynomial.C ((n : ℝ) / 2)) =
      ((n.factorial : ℝ)⁻¹) • boxCenDiff^[n] (Polynomial.X ^ (m + n)) := by
    unfold diffBoxReal
    rw [Polynomial.smul_comp, boxCenDiff_iterate_eq_boxFwdDiff_iterate_comp]
  set Q := boxCenDiff^[n] (Polynomial.X ^ (m + n))
  set w : ℂ := z + (n : ℂ) / 2
  have hw_im : w.im = z.im := by
    simp [w]
  have hw_root : (Q.map (algebraMap ℝ ℂ)).eval w = 0 := by
    have h1 : ((diffBoxReal m n).map (algebraMap ℝ ℂ)).eval (w - (n : ℂ) / 2) = 0 := by
      have : w - (n : ℂ) / 2 = z := by simp [w]
      rw [this]
      exact hz
    have h2 : (((diffBoxReal m n).comp (Polynomial.X - Polynomial.C ((n : ℝ) / 2))).map
        (algebraMap ℝ ℂ)).eval w = 0 := by
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, map_div₀, map_natCast, map_ofNat]
      exact h1
    rw [hQeq, Polynomial.map_smul, Polynomial.eval_smul] at h2
    have hfac : (algebraMap ℝ ℂ) ((n.factorial : ℝ)⁻¹) ≠ 0 := by
      simp [Nat.factorial_ne_zero]
    exact (smul_eq_zero.mp h2).resolve_left hfac
  have hprops := boxCenDiff_iterate_X_pow_props n (m + n) (by omega)
  have hmn_sub : m + n - n = m := by omega
  rw [hmn_sub] at hprops
  have hlc_pos : 0 < ((m + n).descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hQ_deg : Q.natDegree = m := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hprops.1 j hj)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hprops.2.1]
      exact hlc_pos.ne'
  set QC := Q.map (algebraMap ℝ ℂ)
  have hQC_deg : QC.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hQ_deg]
  have hQC_ne : QC ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQC_deg
    omega
  have hQC_lc : QC.leadingCoeff = (((m + n).descFactorial n : ℝ) : ℂ) := by
    rw [Polynomial.leadingCoeff, hQC_deg, Polynomial.coeff_map, hprops.2.1]
    rfl
  have hsplit : QC.Splits := IsAlgClosed.splits QC
  have hcard : QC.roots.card = m := by
    rw [← hQC_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  have hQC_eq : QC = Polynomial.C QC.leadingCoeff *
      (QC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    Polynomial.Splits.eq_prod_roots hsplit
  have hroots_re : ∀ r ∈ QC.roots, r.re = 0 :=
    boxCenDiff_iterate_X_pow_roots_re_zero m n hm n (le_refl n)
  have hw_mem : w ∈ QC.roots := by
    rw [Polynomial.mem_roots hQC_ne, Polynomial.IsRoot.def]
    exact hw_root
  have hvieta := prod_X_sub_C_coeffs QC.roots
  have hsum_zero : QC.roots.sum = 0 := by
    have hcoeff1 : QC.coeff (m - 1) = 0 := by
      rw [Polynomial.coeff_map, hprops.2.2.1 hm, map_zero]
    have hmul : QC.coeff (m - 1) = QC.leadingCoeff *
        ((QC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (m - 1) := by
      conv_lhs => rw [hQC_eq]
      rw [Polynomial.coeff_C_mul]
    rw [hcoeff1, hvieta.2.2.1 (m - 1) (by omega)] at hmul
    have hlc_ne : QC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQC_ne
    have hneg : -QC.roots.sum = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hlc_ne
    exact neg_eq_zero.mp hneg
  by_cases hm2 : m = 1
  · have hcard1 : QC.roots.card = 1 := by omega
    obtain ⟨r0, hr0⟩ := Multiset.card_eq_one.mp hcard1
    rw [hr0] at hw_mem hsum_zero
    have hwr0 : w = r0 := Multiset.mem_singleton.mp hw_mem
    have hr0_zero : r0 = 0 := by simpa using hsum_zero
    rw [← hw_im, hwr0, hr0_zero]
    simp only [Complex.zero_im, abs_zero, one_mul]
    positivity
  · have hm_ge2 : 2 ≤ m := by omega
    have hcoeff2 : QC.coeff (m - 2) =
        (((n : ℝ) / 24 * ((m + n).descFactorial (n + 2) : ℝ)) : ℂ) := by
      rw [Polynomial.coeff_map, hprops.2.2.2 hm_ge2]
      push_cast
      rfl
    have hmul : QC.coeff (m - 2) = QC.leadingCoeff *
        ((QC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (m - 2) := by
      conv_lhs => rw [hQC_eq]
      rw [Polynomial.coeff_C_mul]
    have hdf_rel : ((m + n).descFactorial (n + 2) : ℝ) =
        ((m + n).descFactorial n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      have hnat : (m + n).descFactorial (n + 2) = (m + n).descFactorial n * m * (m - 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have ha : m + n - (n + 1) = m - 1 := by omega
        have hb : m + n - n = m := by omega
        rw [ha, hb]
        ring
      exact_mod_cast hnat
    have hPcoeff2 :
        ((QC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (m - 2) =
          (((n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 24) : ℂ) := by
      have hlc_ne : QC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQC_ne
      apply mul_left_cancel₀ hlc_ne
      rw [← hmul, hcoeff2, hQC_lc, hdf_rel]
      push_cast
      ring
    have hsq_sum : -(QC.roots.map (fun r => r ^ 2)).sum =
        (((n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 12) : ℂ) := by
      have hv := hvieta.2.2.2 (m - 2) (by omega)
      rw [hPcoeff2, hsum_zero] at hv
      have h2 : 2 * (((n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 24) : ℂ) =
          (((n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 12) : ℂ) := by
        push_cast
        ring
      rw [h2] at hv
      simpa using hv.symm
    have hre_sum : (QC.roots.map (fun r => r.im ^ 2)).sum =
        (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 12 := by
      have hmap : ∀ r ∈ QC.roots, (-(r ^ 2)).re = r.im ^ 2 := by
        intro r hr
        have hrr := hroots_re r hr
        simp [sq, Complex.mul_re, hrr]
      have h1 : (-(QC.roots.map (fun r => r ^ 2)).sum).re =
          (QC.roots.map (fun r => r.im ^ 2)).sum := by
        have hre_ms : ((QC.roots.map (fun r => r ^ 2)).sum).re =
            ((QC.roots.map (fun r => r ^ 2)).map Complex.re).sum :=
          map_multiset_sum Complex.reAddGroupHom _
        rw [Complex.neg_re, hre_ms, ← Multiset.sum_map_neg, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl ?_
        intro r hr
        simpa using hmap r hr
      have h2 := congrArg Complex.re hsq_sum
      rw [h1] at h2
      simpa using h2
    have hw_sq_le : w.im ^ 2 ≤ (QC.roots.map (fun r => r.im ^ 2)).sum := by
      exact Multiset.single_le_sum (fun x hx => by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
        exact sq_nonneg r.im) (w.im ^ 2) (Multiset.mem_map_of_mem _ hw_mem)
    have hbound_sq : z.im ^ 2 ≤ (1 * (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [← hw_im]
      have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.sub_le m 1
      have hsq : (1 * (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (n : ℝ) := by
        rw [one_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hsq]
      have h12 : (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 12 ≤ (m : ℝ) ^ 2 * (n : ℝ) := by
        have hmn0 : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
        have h1 : (n : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (m : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm1_le hmn0
        nlinarith
      linarith
    have hrhs_nonneg : 0 ≤ 1 * (m : ℝ) * Real.sqrt (n : ℝ) := by positivity
    exact abs_le_of_sq_le_sq hbound_sq hrhs_nonneg
