import OMAReductions.R_Erdos61_erdos_61_R1_H1_R1

-- Step Erdos61.erdos_61.R1.H1.R1.H2: hypothesis H2 of reduction Erdos61.erdos_61.R1.H1.R1
-- Credit: @wojcik-kacper

open Filter SimpleGraph Finset

private lemma ramsey_clique_or_indep {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (k s t : ℕ), s + t = k → ∀ (S : Finset V), (s + t).choose s ≤ S.card →
      (∃ C : Finset V, C ⊆ S ∧ C.card = s + 1 ∧ G.IsClique (C : Set V)) ∨
      (∃ I : Finset V, I ⊆ S ∧ I.card = t + 1 ∧ G.IsIndepSet (I : Set V)) := by
  intro k
  induction k with
  | zero =>
    intro s t hst S hcard
    have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    subst hs
    subst ht
    obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hcard)
    exact Or.inl ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, by simp⟩
  | succ k ih =>
    intro s t hst S hcard
    rcases s with _ | s
    · obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hcard)
      exact Or.inl ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, by simp⟩
    · rcases t with _ | t
      · obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hcard)
        exact Or.inr ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, by simp⟩
      · have hpos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hcard
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        let N := S.filter (fun w => G.Adj v w)
        let M := S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
        have hsub : S ⊆ insert v (N ∪ M) := by
          intro w hw
          by_cases h1 : w = v
          · rw [h1]
            exact mem_insert_self v _
          · by_cases h2 : G.Adj v w
            · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hw, h2⟩))
            · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hw, h1, h2⟩))
        have hScard : S.card ≤ N.card + M.card + 1 := by
          have h1 := card_le_card hsub
          have h2 := card_insert_le v (N ∪ M)
          have h3 := card_union_le N M
          omega
        have hpas : (s + 1 + (t + 1)).choose (s + 1) =
            (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
          have h1 : s + 1 + (t + 1) = (s + t + 1) + 1 := by omega
          have h2 : s + (t + 1) = s + t + 1 := by omega
          have h3 : s + 1 + t = s + t + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hbranch : (s + (t + 1)).choose s ≤ N.card ∨ (s + 1 + t).choose (s + 1) ≤ M.card := by
          omega
        rcases hbranch with hN | hM
        · rcases ih s (t + 1) (by omega) N hN with ⟨C, hCN, hCc, hCq⟩ | ⟨I, hIN, hIc, hIi⟩
          · have hvC : v ∉ C := fun h => G.irrefl (mem_filter.mp (hCN h)).2
            refine Or.inl ⟨insert v C, ?_, ?_, ?_⟩
            · intro w hw
              rcases mem_insert.mp hw with rfl | hw
              · exact hv
              · exact (mem_filter.mp (hCN hw)).1
            · rw [card_insert_of_notMem hvC, hCc]
            · intro a ha b hb hab
              rw [mem_coe, mem_insert] at ha hb
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact absurd rfl hab
              · exact (mem_filter.mp (hCN hb)).2
              · exact (mem_filter.mp (hCN ha)).2.symm
              · exact hCq (mem_coe.mpr ha) (mem_coe.mpr hb) hab
          · exact Or.inr ⟨I, hIN.trans (filter_subset _ _), hIc, hIi⟩
        · rcases ih (s + 1) t (by omega) M hM with ⟨C, hCM, hCc, hCq⟩ | ⟨I, hIM, hIc, hIi⟩
          · exact Or.inl ⟨C, hCM.trans (filter_subset _ _), hCc, hCq⟩
          · have hvI : v ∉ I := fun h => (mem_filter.mp (hIM h)).2.1 rfl
            refine Or.inr ⟨insert v I, ?_, ?_, ?_⟩
            · intro w hw
              rcases mem_insert.mp hw with rfl | hw
              · exact hv
              · exact (mem_filter.mp (hIM hw)).1
            · rw [card_insert_of_notMem hvI, hIc]
            · intro a ha b hb hab
              rw [mem_coe, mem_insert] at ha hb
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact absurd rfl hab
              · exact (mem_filter.mp (hIM hb)).2.2
              · exact fun h => (mem_filter.mp (hIM ha)).2.2 h.symm
              · exact hIi (mem_coe.mpr ha) (mem_coe.mpr hb) hab

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H1_R1.H2 := by
  intro m
  rcases m with _ | m'
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun n G hG => ?_⟩
    exact absurd ⟨Function.Embedding.ofIsEmpty, by ext a; exact a.elim0⟩ hG
  · let c : ℝ := 1 / ((m' : ℝ) + 2)
    have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    unfold Erdos61.IsErdosHajnalLowerBound
    refine Filter.eventually_atTop.mpr ⟨(2 ^ m' + 2) ^ (m' + 2), fun n hn G hG => ?_⟩
    classical
    let x : ℝ := (n : ℝ) ^ c
    have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) c
    have hxpow : x ^ (m' + 2) = (n : ℝ) := by
      dsimp only [x, c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hmul : 1 / ((m' : ℝ) + 2) * ((m' + 2 : ℕ) : ℝ) = 1 := by
        push_cast
        have hne : (m' : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hmul, Real.rpow_one]
    have hxge : (2 : ℝ) ^ m' + 2 ≤ x := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have h1 : x ^ (m' + 2) < ((2 : ℝ) ^ m' + 2) ^ (m' + 2) :=
        pow_lt_pow_left₀ hlt hx0 (by omega)
      have h2 : (((2 ^ m' + 2) ^ (m' + 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast at h2
      linarith
    have hx1 : 1 ≤ x := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
      linarith
    have h2pow : (2 : ℝ) ^ m' ≤ x := by linarith
    let s : ℕ := ⌈x⌉₊
    have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 2 * x := by
      have hceil : (s : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
      push_cast
      linarith
    have hchoose_le : (s + m').choose s ≤ (univ : Finset (Fin n)).card := by
      rw [Nat.choose_symm_add, card_univ, Fintype.card_fin]
      have h1 : (s + m').choose m' ≤ (s + 1) ^ m' := Nat.choose_add_le_add_one_pow s m'
      have h2 : (((s + 1) ^ m' : ℕ) : ℝ) ≤ (n : ℝ) := by
        calc
          (((s + 1) ^ m' : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) ^ m' := by push_cast; rfl
          _ ≤ (2 * x) ^ m' := pow_le_pow_left₀ (Nat.cast_nonneg _) hs1 m'
          _ = (2 : ℝ) ^ m' * x ^ m' := mul_pow 2 x m'
          _ ≤ x ^ 2 * x ^ m' := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 m')
            nlinarith
          _ = x ^ (m' + 2) := by
            rw [mul_comm, ← pow_add]
          _ = (n : ℝ) := hxpow
      exact h1.trans (Nat.cast_le.mp h2)
    rcases ramsey_clique_or_indep G (s + m') s m' rfl univ hchoose_le with
      ⟨C, -, hCc, hCq⟩ | ⟨I, -, hIc, hIi⟩
    · right
      have h1 : (C.card : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_le.mpr hCq.card_le_cliqueNum
      have h2 : x ≤ (s : ℝ) := Nat.le_ceil x
      have h3 : (s : ℝ) ≤ (C.card : ℝ) := by
        rw [hCc]
        push_cast
        linarith
      exact h2.trans (h3.trans h1)
    · exfalso
      have hbot : ∃ g : Fin (m' + 1) ↪ Fin n,
          (⊥ : SimpleGraph (Fin (m' + 1))) = G.comap g := by
        refine ⟨(I.orderEmbOfFin hIc).toEmbedding, ?_⟩
        ext a b
        change False ↔ G.Adj (I.orderEmbOfFin hIc a) (I.orderEmbOfFin hIc b)
        constructor
        · exact False.elim
        · intro hadj
          exact hIi (mem_coe.mpr (I.orderEmbOfFin_mem hIc a))
            (mem_coe.mpr (I.orderEmbOfFin_mem hIc b)) (G.ne_of_adj hadj) hadj
      exact hG hbot
