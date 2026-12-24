import Twenty
open Finset
namespace WardShell

theorem advance (k m : ℕ) (a b l u x y g : ℝ)
    (prev : a ≤ block k m + (stepH (k+m))^2)
    (i : l ≤ stepH (k+m) ∧ stepH (k+m) ≤ u)
    (j : x ≤ stepH (k+m+1) ∧ stepH (k+m+1) ≤ y)
    (p : y-l ≤ g ∧ u-x ≤ g) (q : b ≤ a-g^2) :
    b ≤ block k (m+1) + (stepH (k+(m+1)))^2 := by
  have e : |stepH (k+m+1)-stepH (k+m)| ≤ g :=
    abs_le.mpr ⟨by linarith [i.2,j.1,p.2],by linarith [i.1,j.2,p.1]⟩
  have r := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at r
  rw [← Nat.add_assoc k m 1, nextBlock]
  linarith

theorem baseLow (k : ℕ) (l u : ℝ) (x : l ≤ stepH k ∧ stepH k ≤ u) (b : u ≤ 0) :
    u^2 ≤ block k 0 + (stepH (k+0))^2 := by
  simp only [block,range_zero,sum_empty,zero_add,Nat.add_zero]
  nlinarith [x.2]

theorem positiveEnd (k m : ℕ) (l u a : ℝ)
    (i : l ≤ stepH (k+m) ∧ stepH (k+m) ≤ u)
    (prev : a ≤ block k m + (stepH (k+m))^2) (p : u ≤ 0 ∧ l^2 < a) :
    0 < block k m := by
  nlinarith [i.1,i.2,p.1,p.2]

theorem stepAt1 : (-250000000/1000000000) ≤ stepH 1 ∧ stepH 1 ≤ (-250000000/1000000000) := by
  exact stepBracket 1 _ _ (-250000000/1000000000) (-250000000/1000000000) massAt1 (by decide) (by norm_num) (by norm_num)

theorem stepAt6 : (-31007890/1000000000) ≤ stepH 6 ∧ stepH 6 ≤ (-30814430/1000000000) := by
  exact stepBracket 6 _ _ (-31007890/1000000000) (-30814430/1000000000) massAt6 (by decide) (by norm_num) (by norm_num)

theorem stepAt7 : (-14826804/1000000000) ≤ stepH 7 ∧ stepH 7 ≤ (-14633334/1000000000) := by
  exact stepBracket 7 _ _ (-14826804/1000000000) (-14633334/1000000000) massAt7 (by decide) (by norm_num) (by norm_num)

theorem stepAt8 : (-18476403/1000000000) ≤ stepH 8 ∧ stepH 8 ≤ (-18325926/1000000000) := by
  exact stepBracket 8 _ _ (-18476403/1000000000) (-18325926/1000000000) massAt8 (by decide) (by norm_num) (by norm_num)

theorem stepAt9 : (-20336678/1000000000) ≤ stepH 9 ∧ stepH 9 ≤ (-20216296/1000000000) := by
  exact stepBracket 9 _ _ (-20336678/1000000000) (-20216296/1000000000) massAt9 (by decide) (by norm_num) (by norm_num)

theorem stepAt10 : (-21184555/1000000000) ≤ stepH 10 ∧ stepH 10 ≤ (-21086061/1000000000) := by
  exact stepBracket 10 _ _ (-21184555/1000000000) (-21086061/1000000000) massAt10 (by decide) (by norm_num) (by norm_num)

theorem stepAt11 : (-12375299/1000000000) ≤ stepH 11 ∧ stepH 11 ≤ (-12272695/1000000000) := by
  exact stepBracket 11 _ _ (-12375299/1000000000) (-12272695/1000000000) massAt11 (by decide) (by norm_num) (by norm_num)

theorem stepAt12 : (-13676535/1000000000) ≤ stepH 12 ∧ stepH 12 ≤ (-13589716/1000000000) := by
  exact stepBracket 12 _ _ (-13676535/1000000000) (-13589716/1000000000) massAt12 (by decide) (by norm_num) (by norm_num)

theorem stepAt13 : (-7433198/1000000000) ≤ stepH 13 ∧ stepH 13 ≤ (-7343895/1000000000) := by
  exact stepBracket 13 _ _ (-7433198/1000000000) (-7343895/1000000000) massAt13 (by decide) (by norm_num) (by norm_num)

theorem stepAt14 : (-8823058/1000000000) ≤ stepH 14 ∧ stepH 14 ≤ (-8745661/1000000000) := by
  exact stepBracket 14 _ _ (-8823058/1000000000) (-8745661/1000000000) massAt14 (by decide) (by norm_num) (by norm_num)

theorem stepAt15 : (-9803509/1000000000) ≤ stepH 15 ∧ stepH 15 ≤ (-9735787/1000000000) := by
  exact stepBracket 15 _ _ (-9803509/1000000000) (-9735787/1000000000) massAt15 (by decide) (by norm_num) (by norm_num)

theorem stepAt16 : (-10488390/1000000000) ≤ stepH 16 ∧ stepH 16 ≤ (-10428635/1000000000) := by
  exact stepBracket 16 _ _ (-10488390/1000000000) (-10428635/1000000000) massAt16 (by decide) (by norm_num) (by norm_num)

theorem stepAt17 : (-6329296/1000000000) ≤ stepH 17 ∧ stepH 17 ≤ (-6267325/1000000000) := by
  exact stepBracket 17 _ _ (-6329296/1000000000) (-6267325/1000000000) massAt17 (by decide) (by norm_num) (by norm_num)

theorem stepAt18 : (-7125042/1000000000) ≤ stepH 18 ∧ stepH 18 ≤ (-7069595/1000000000) := by
  exact stepBracket 18 _ _ (-7125042/1000000000) (-7069595/1000000000) massAt18 (by decide) (by norm_num) (by norm_num)

theorem witness2 : 0 < block 1 1 := by
  have v0 := baseLow 1 _ _ stepAt1 (by norm_num)
  have v1 := advance 1 0 _ (42464465192105775/1000000000000000000) _ _ _ _ (141546935/1000000000) v0 stepAt1 stepAt2 (by norm_num) (by norm_num)
  exact positiveEnd 1 1 _ _ _ stepAt2 v1 (by norm_num)

theorem witness3 : 0 < block 2 1 := by
  have v0 := baseLow 2 _ _ stepAt2 (by norm_num)
  have v1 := advance 2 0 _ (8302869670171089/1000000000000000000) _ _ _ _ (58814944/1000000000) v0 stepAt2 stepAt3 (by norm_num) (by norm_num)
  exact positiveEnd 2 1 _ _ _ stepAt3 v1 (by norm_num)

theorem witness4 : 0 < block 3 2 := by
  have v0 := baseLow 3 _ _ stepAt3 (by norm_num)
  have v1 := advance 3 0 _ (2481549693026360/1000000000000000000) _ _ _ _ (5235037/1000000000) v0 stepAt3 stepAt4 (by norm_num) (by norm_num)
  have v2 := advance 3 1 _ (1649170992277684/1000000000000000000) _ _ _ _ (28850974/1000000000) v1 stepAt4 stepAt5 (by norm_num) (by norm_num)
  exact positiveEnd 3 2 _ _ _ stepAt5 v2 (by norm_num)

theorem witness5 : 0 < block 4 1 := by
  have v0 := baseLow 4 _ _ stepAt4 (by norm_num)
  have v1 := advance 4 0 _ (2198529421223180/1000000000000000000) _ _ _ _ (28850974/1000000000) v0 stepAt4 stepAt5 (by norm_num) (by norm_num)
  exact positiveEnd 4 1 _ _ _ stepAt5 v1 (by norm_num)

theorem witness6 : 0 < block 5 2 := by
  have v0 := baseLow 5 _ _ stepAt5 (by norm_num)
  have v1 := advance 5 0 _ (680287742145980/1000000000000000000) _ _ _ _ (4534354/1000000000) v0 stepAt5 stepAt6 (by norm_num) (by norm_num)
  have v2 := advance 5 1 _ (412161657948844/1000000000000000000) _ _ _ _ (16374556/1000000000) v1 stepAt6 stepAt7 (by norm_num) (by norm_num)
  exact positiveEnd 5 2 _ _ _ stepAt7 v2 (by norm_num)

theorem witness7 : 0 < block 6 1 := by
  have v0 := baseLow 6 _ _ stepAt6 (by norm_num)
  have v1 := advance 6 0 _ (681403012027764/1000000000000000000) _ _ _ _ (16374556/1000000000) v0 stepAt6 stepAt7 (by norm_num) (by norm_num)
  exact positiveEnd 6 1 _ _ _ stepAt7 v1 (by norm_num)

theorem witness8 : 0 < block 7 6 := by
  have v0 := baseLow 7 _ _ stepAt7 (by norm_num)
  have v1 := advance 7 0 _ (199365284616795/1000000000000000000) _ _ _ _ (3843069/1000000000) v0 stepAt7 stepAt8 (by norm_num) (by norm_num)
  have v2 := advance 7 1 _ (195322161011291/1000000000000000000) _ _ _ _ (2010752/1000000000) v1 stepAt8 stepAt9 (by norm_num) (by norm_num)
  have v3 := advance 7 2 _ (194384635520210/1000000000000000000) _ _ _ _ (968259/1000000000) v2 stepAt9 stepAt10 (by norm_num) (by norm_num)
  have v4 := advance 7 3 _ (114963386860610/1000000000000000000) _ _ _ _ (8911860/1000000000) v3 stepAt10 stepAt11 (by norm_num) (by norm_num)
  have v5 := advance 7 4 _ (112992620115010/1000000000000000000) _ _ _ _ (1403840/1000000000) v4 stepAt11 stepAt12 (by norm_num) (by norm_num)
  have v6 := advance 7 5 _ (72890290745410/1000000000000000000) _ _ _ _ (6332640/1000000000) v5 stepAt12 stepAt13 (by norm_num) (by norm_num)
  exact positiveEnd 7 6 _ _ _ stepAt13 v6 (by norm_num)

theorem witness9 : 0 < block 8 3 := by
  have v0 := baseLow 8 _ _ stepAt8 (by norm_num)
  have v1 := advance 8 0 _ (331796440151972/1000000000000000000) _ _ _ _ (2010752/1000000000) v0 stepAt8 stepAt9 (by norm_num) (by norm_num)
  have v2 := advance 8 1 _ (330858914660891/1000000000000000000) _ _ _ _ (968259/1000000000) v1 stepAt9 stepAt10 (by norm_num) (by norm_num)
  have v3 := advance 8 2 _ (251437666001291/1000000000000000000) _ _ _ _ (8911860/1000000000) v2 stepAt10 stepAt11 (by norm_num) (by norm_num)
  exact positiveEnd 8 3 _ _ _ stepAt11 v3 (by norm_num)

theorem witness10 : 0 < block 9 2 := by
  have v0 := baseLow 9 _ _ stepAt9 (by norm_num)
  have v1 := advance 9 0 _ (407761098468535/1000000000000000000) _ _ _ _ (968259/1000000000) v0 stepAt9 stepAt10 (by norm_num) (by norm_num)
  have v2 := advance 9 1 _ (328339849808935/1000000000000000000) _ _ _ _ (8911860/1000000000) v1 stepAt10 stepAt11 (by norm_num) (by norm_num)
  exact positiveEnd 9 2 _ _ _ stepAt11 v2 (by norm_num)

theorem witness11 : 0 < block 10 1 := by
  have v0 := baseLow 10 _ _ stepAt10 (by norm_num)
  have v1 := advance 10 0 _ (365200719836121/1000000000000000000) _ _ _ _ (8911860/1000000000) v0 stepAt10 stepAt11 (by norm_num) (by norm_num)
  exact positiveEnd 10 1 _ _ _ stepAt11 v1 (by norm_num)

theorem witness12 : 0 < block 11 2 := by
  have v0 := baseLow 11 _ _ stepAt11 (by norm_num)
  have v1 := advance 11 0 _ (148648275817425/1000000000000000000) _ _ _ _ (1403840/1000000000) v0 stepAt11 stepAt12 (by norm_num) (by norm_num)
  have v2 := advance 11 1 _ (108545946447825/1000000000000000000) _ _ _ _ (6332640/1000000000) v1 stepAt12 stepAt13 (by norm_num) (by norm_num)
  exact positiveEnd 11 2 _ _ _ stepAt13 v2 (by norm_num)

theorem witness13 : 0 < block 12 1 := by
  have v0 := baseLow 12 _ _ stepAt12 (by norm_num)
  have v1 := advance 12 0 _ (144578051591056/1000000000000000000) _ _ _ _ (6332640/1000000000) v0 stepAt12 stepAt13 (by norm_num) (by norm_num)
  exact positiveEnd 12 1 _ _ _ stepAt13 v1 (by norm_num)

theorem witness14 : 0 < block 13 6 := by
  have v0 := baseLow 13 _ _ stepAt13 (by norm_num)
  have v1 := advance 13 0 _ (51744870590456/1000000000000000000) _ _ _ _ (1479163/1000000000) v0 stepAt13 stepAt14 (by norm_num) (by norm_num)
  have v2 := advance 13 1 _ (50625828199352/1000000000000000000) _ _ _ _ (1057848/1000000000) v1 stepAt14 stepAt15 (by norm_num) (by norm_num)
  have v3 := advance 13 2 _ (50059416923743/1000000000000000000) _ _ _ _ (752603/1000000000) v2 stepAt15 stepAt16 (by norm_num) (by norm_num)
  have v4 := advance 13 3 _ (32242027189518/1000000000000000000) _ _ _ _ (4221065/1000000000) v3 stepAt16 stepAt17 (by norm_num) (by norm_num)
  have v5 := advance 13 4 _ (31506348737429/1000000000000000000) _ _ _ _ (857717/1000000000) v4 stepAt17 stepAt18 (by norm_num) (by norm_num)
  have v6 := advance 13 5 _ (20465521682353/1000000000000000000) _ _ _ _ (3322774/1000000000) v5 stepAt18 stepAt19 (by norm_num) (by norm_num)
  exact positiveEnd 13 6 _ _ _ stepAt19 v6 (by norm_num)

theorem witness15 : 0 < block 14 3 := by
  have v0 := baseLow 14 _ _ stepAt14 (by norm_num)
  have v1 := advance 14 0 _ (75367543935817/1000000000000000000) _ _ _ _ (1057848/1000000000) v0 stepAt14 stepAt15 (by norm_num) (by norm_num)
  have v2 := advance 14 1 _ (74801132660208/1000000000000000000) _ _ _ _ (752603/1000000000) v1 stepAt15 stepAt16 (by norm_num) (by norm_num)
  have v3 := advance 14 2 _ (56983742925983/1000000000000000000) _ _ _ _ (4221065/1000000000) v2 stepAt16 stepAt17 (by norm_num) (by norm_num)
  exact positiveEnd 14 3 _ _ _ stepAt17 v3 (by norm_num)

theorem witness16 : 0 < block 15 2 := by
  have v0 := baseLow 15 _ _ stepAt15 (by norm_num)
  have v1 := advance 15 0 _ (94219137233760/1000000000000000000) _ _ _ _ (752603/1000000000) v0 stepAt15 stepAt16 (by norm_num) (by norm_num)
  have v2 := advance 15 1 _ (76401747499535/1000000000000000000) _ _ _ _ (4221065/1000000000) v1 stepAt16 stepAt17 (by norm_num) (by norm_num)
  exact positiveEnd 15 2 _ _ _ stepAt17 v2 (by norm_num)

theorem witness17 : 0 < block 16 1 := by
  have v0 := baseLow 16 _ _ stepAt16 (by norm_num)
  have v1 := advance 16 0 _ (90939038229000/1000000000000000000) _ _ _ _ (4221065/1000000000) v0 stepAt16 stepAt17 (by norm_num) (by norm_num)
  exact positiveEnd 16 1 _ _ _ stepAt17 v1 (by norm_num)

theorem witness18 : 0 < block 17 2 := by
  have v0 := baseLow 17 _ _ stepAt17 (by norm_num)
  have v1 := advance 17 0 _ (38543684203536/1000000000000000000) _ _ _ _ (857717/1000000000) v0 stepAt17 stepAt18 (by norm_num) (by norm_num)
  have v2 := advance 17 1 _ (27502857148460/1000000000000000000) _ _ _ _ (3322774/1000000000) v1 stepAt18 stepAt19 (by norm_num) (by norm_num)
  exact positiveEnd 17 2 _ _ _ stepAt19 v2 (by norm_num)

theorem witness19 : 0 < block 18 1 := by
  have v0 := baseLow 18 _ _ stepAt18 (by norm_num)
  have v1 := advance 18 0 _ (38938346408949/1000000000000000000) _ _ _ _ (3322774/1000000000) v0 stepAt18 stepAt19 (by norm_num) (by norm_num)
  exact positiveEnd 18 1 _ _ _ stepAt19 v1 (by norm_num)

theorem earlierPositive : ∀ a : ℕ, 2 ≤ a → a < 20 → ∃ m : ℕ, 0 < m ∧ a+m-1 ≤ 19 ∧ 0 < block (a-1) m := by
  intro a lo hi
  have h : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide,witness2⟩
  · exact ⟨1,by decide,by decide,witness3⟩
  · exact ⟨2,by decide,by decide,witness4⟩
  · exact ⟨1,by decide,by decide,witness5⟩
  · exact ⟨2,by decide,by decide,witness6⟩
  · exact ⟨1,by decide,by decide,witness7⟩
  · exact ⟨6,by decide,by decide,witness8⟩
  · exact ⟨3,by decide,by decide,witness9⟩
  · exact ⟨2,by decide,by decide,witness10⟩
  · exact ⟨1,by decide,by decide,witness11⟩
  · exact ⟨2,by decide,by decide,witness12⟩
  · exact ⟨1,by decide,by decide,witness13⟩
  · exact ⟨6,by decide,by decide,witness14⟩
  · exact ⟨3,by decide,by decide,witness15⟩
  · exact ⟨2,by decide,by decide,witness16⟩
  · exact ⟨1,by decide,by decide,witness17⟩
  · exact ⟨2,by decide,by decide,witness18⟩
  · exact ⟨1,by decide,by decide,witness19⟩

theorem firstPersistent : ∀ a : ℕ, 2 ≤ a → (∀ m : ℕ, 0 < m → block (a-1) m < 0) → 20 ≤ a := by
  intro a h allneg
  by_contra! early
  obtain ⟨m,p,_,v⟩ := earlierPositive a h early
  exact (not_lt_of_ge v.le) (allneg m p)
end WardShell
