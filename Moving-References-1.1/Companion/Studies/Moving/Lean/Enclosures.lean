import LogTools
namespace WardShell
theorem massAt0 : (0/128000000) ≤ thetaSum 0 ∧ thetaSum 0 ≤ (0/128000000) := by
  simp [thetaSum]
theorem massAt1 : (0/128000000) ≤ thetaSum 1 ∧ thetaSum 1 ≤ (0/128000000) := by
  exact skipComposite 0 _ _ massAt0 (by decide)
theorem massAt2 : (88722816/128000000) ≤ thetaSum 2 ∧ thetaSum 2 ≤ (89416092/128000000) := by
  exact addPrime 1 128 _ _ (88722816/128000000) (89416092/128000000) massAt1 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem stepAt2 : (-108904417/1000000000) ≤ stepH 2 ∧ stepH 2 ≤ (-108453065/1000000000) := by
  exact stepBracket 2 _ _ (-108904417/1000000000) (-108453065/1000000000) massAt2 (by decide) (by norm_num) (by norm_num)
theorem massAt3 : (228738510/128000000) ≤ thetaSum 3 ∧ thetaSum 3 ≤ (230125136/128000000) := by
  exact addPrime 2 202 _ _ (228738510/128000000) (230125136/128000000) massAt2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem stepAt3 : (-50540850/1000000000) ≤ stepH 3 ∧ stepH 3 ≤ (-50089473/1000000000) := by
  exact stepBracket 3 _ _ (-50540850/1000000000) (-50089473/1000000000) massAt3 (by decide) (by norm_num) (by norm_num)
theorem massAt4 : (228738510/128000000) ≤ thetaSum 4 ∧ thetaSum 4 ≤ (230125136/128000000) := by
  exact skipComposite 3 _ _ massAt3 (by decide)
theorem stepAt4 : (-55324510/1000000000) ≤ stepH 4 ∧ stepH 4 ≤ (-55053684/1000000000) := by
  exact stepBracket 4 _ _ (-55324510/1000000000) (-55053684/1000000000) massAt4 (by decide) (by norm_num) (by norm_num)
theorem massAt5 : (434603169/128000000) ≤ thetaSum 5 ∧ thetaSum 5 ≤ (436683240/128000000) := by
  exact addPrime 4 297 _ _ (434603169/128000000) (436683240/128000000) massAt4 (by decide) (by rw [show (297:ℕ) = 200*1+97 by decide, pow_add, pow_mul]; norm_num) (by rw [show (297+1:ℕ) = 200*1+98 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt5 : (-26744380/1000000000) ≤ stepH 5 ∧ stepH 5 ≤ (-26473536/1000000000) := by
  exact stepBracket 5 _ _ (-26744380/1000000000) (-26473536/1000000000) massAt5 (by decide) (by norm_num) (by norm_num)
theorem massAt6 : (434603169/128000000) ≤ thetaSum 6 ∧ thetaSum 6 ≤ (436683240/128000000) := by
  exact skipComposite 5 _ _ massAt5 (by decide)
theorem massAt7 : (683442942/128000000) ≤ thetaSum 7 ∧ thetaSum 7 ≤ (686216520/128000000) := by
  exact addPrime 6 359 _ _ (683442942/128000000) (686216520/128000000) massAt6 (by decide) (by rw [show (359:ℕ) = 200*1+159 by decide, pow_add, pow_mul]; norm_num) (by rw [show (359+1:ℕ) = 200*1+160 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt8 : (683442942/128000000) ≤ thetaSum 8 ∧ thetaSum 8 ≤ (686216520/128000000) := by
  exact skipComposite 7 _ _ massAt7 (by decide)
theorem massAt9 : (683442942/128000000) ≤ thetaSum 9 ∧ thetaSum 9 ≤ (686216520/128000000) := by
  exact skipComposite 8 _ _ massAt8 (by decide)
theorem massAt10 : (683442942/128000000) ≤ thetaSum 10 ∧ thetaSum 10 ≤ (686216520/128000000) := by
  exact skipComposite 9 _ _ massAt9 (by decide)
theorem massAt11 : (989813916/128000000) ≤ thetaSum 11 ∧ thetaSum 11 ≤ (993281084/128000000) := by
  exact addPrime 10 442 _ _ (989813916/128000000) (993281084/128000000) massAt10 (by decide) (by rw [show (442:ℕ) = 200*2+42 by decide, pow_add, pow_mul]; norm_num) (by rw [show (442+1:ℕ) = 200*2+43 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt12 : (989813916/128000000) ≤ thetaSum 12 ∧ thetaSum 12 ≤ (993281084/128000000) := by
  exact skipComposite 11 _ _ massAt11 (by decide)
theorem massAt13 : (1317672447/128000000) ≤ thetaSum 13 ∧ thetaSum 13 ≤ (1321833236/128000000) := by
  exact addPrime 12 473 _ _ (1317672447/128000000) (1321833236/128000000) massAt12 (by decide) (by rw [show (473:ℕ) = 200*2+73 by decide, pow_add, pow_mul]; norm_num) (by rw [show (473+1:ℕ) = 200*2+74 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt14 : (1317672447/128000000) ≤ thetaSum 14 ∧ thetaSum 14 ≤ (1321833236/128000000) := by
  exact skipComposite 13 _ _ massAt13 (by decide)
theorem massAt15 : (1317672447/128000000) ≤ thetaSum 15 ∧ thetaSum 15 ≤ (1321833236/128000000) := by
  exact skipComposite 14 _ _ massAt14 (by decide)
theorem massAt16 : (1317672447/128000000) ≤ thetaSum 16 ∧ thetaSum 16 ≤ (1321833236/128000000) := by
  exact skipComposite 15 _ _ massAt15 (by decide)
theorem massAt17 : (1680188328/128000000) ≤ thetaSum 17 ∧ thetaSum 17 ≤ (1685042788/128000000) := by
  exact addPrime 16 523 _ _ (1680188328/128000000) (1685042788/128000000) massAt16 (by decide) (by rw [show (523:ℕ) = 200*2+123 by decide, pow_add, pow_mul]; norm_num) (by rw [show (523+1:ℕ) = 200*2+124 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt18 : (1680188328/128000000) ≤ thetaSum 18 ∧ thetaSum 18 ≤ (1685042788/128000000) := by
  exact skipComposite 17 _ _ massAt17 (by decide)
theorem massAt19 : (2056567149/128000000) ≤ thetaSum 19 ∧ thetaSum 19 ≤ (2062115300/128000000) := by
  exact addPrime 18 543 _ _ (2056567149/128000000) (2062115300/128000000) massAt18 (by decide) (by rw [show (543:ℕ) = 200*2+143 by decide, pow_add, pow_mul]; norm_num) (by rw [show (543+1:ℕ) = 200*2+144 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt19 : (-3859302/1000000000) ≤ stepH 19 ∧ stepH 19 ≤ (-3802268/1000000000) := by
  exact stepBracket 19 _ _ (-3859302/1000000000) (-3802268/1000000000) massAt19 (by decide) (by norm_num) (by norm_num)
theorem massAt20 : (2056567149/128000000) ≤ thetaSum 20 ∧ thetaSum 20 ≤ (2062115300/128000000) := by
  exact skipComposite 19 _ _ massAt19 (by decide)
theorem stepAt20 : (-4682226/1000000000) ≤ stepH 20 ∧ stepH 20 ≤ (-4630624/1000000000) := by
  exact stepBracket 20 _ _ (-4682226/1000000000) (-4630624/1000000000) massAt20 (by decide) (by norm_num) (by norm_num)
theorem massAt21 : (2056567149/128000000) ≤ thetaSum 21 ∧ thetaSum 21 ≤ (2062115300/128000000) := by
  exact skipComposite 20 _ _ massAt20 (by decide)
theorem stepAt21 : (-5338820/1000000000) ≤ stepH 21 ∧ stepH 21 ≤ (-5291909/1000000000) := by
  exact stepBracket 21 _ _ (-5338820/1000000000) (-5291909/1000000000) massAt21 (by decide) (by norm_num) (by norm_num)
theorem massAt22 : (2056567149/128000000) ≤ thetaSum 22 ∧ thetaSum 22 ≤ (2062115300/128000000) := by
  exact skipComposite 21 _ _ massAt21 (by decide)
theorem stepAt22 : (-5862717/1000000000) ≤ stepH 22 ∧ stepH 22 ≤ (-5819885/1000000000) := by
  exact stepBracket 22 _ _ (-5862717/1000000000) (-5819885/1000000000) massAt22 (by decide) (by norm_num) (by norm_num)
theorem massAt23 : (2457899262/128000000) ≤ thetaSum 23 ∧ thetaSum 23 ≤ (2464141140/128000000) := by
  exact addPrime 22 579 _ _ (2457899262/128000000) (2464141140/128000000) massAt22 (by decide) (by rw [show (579:ℕ) = 200*2+179 by decide, pow_add, pow_mul]; norm_num) (by rw [show (579+1:ℕ) = 200*2+180 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt23 : (-3439912/1000000000) ≤ stepH 23 ∧ stepH 23 ≤ (-3395740/1000000000) := by
  exact stepBracket 23 _ _ (-3439912/1000000000) (-3395740/1000000000) massAt23 (by decide) (by norm_num) (by norm_num)
theorem massAt24 : (2457899262/128000000) ≤ thetaSum 24 ∧ thetaSum 24 ≤ (2464141140/128000000) := by
  exact skipComposite 23 _ _ massAt23 (by decide)
theorem stepAt24 : (-3998052/1000000000) ≤ stepH 24 ∧ stepH 24 ≤ (-3957414/1000000000) := by
  exact stepBracket 24 _ _ (-3998052/1000000000) (-3957414/1000000000) massAt24 (by decide) (by norm_num) (by norm_num)
theorem massAt25 : (2457899262/128000000) ≤ thetaSum 25 ∧ thetaSum 25 ≤ (2464141140/128000000) := by
  exact skipComposite 24 _ _ massAt24 (by decide)
theorem stepAt25 : (-4459741/1000000000) ≤ stepH 25 ∧ stepH 25 ≤ (-4422228/1000000000) := by
  exact stepBracket 25 _ _ (-4459741/1000000000) (-4422228/1000000000) massAt25 (by decide) (by norm_num) (by norm_num)
theorem massAt26 : (2457899262/128000000) ≤ thetaSum 26 ∧ thetaSum 26 ≤ (2464141140/128000000) := by
  exact skipComposite 25 _ _ massAt25 (by decide)
theorem stepAt26 : (-4841640/1000000000) ≤ stepH 26 ∧ stepH 26 ≤ (-4806906/1000000000) := by
  exact stepBracket 26 _ _ (-4841640/1000000000) (-4806906/1000000000) massAt26 (by decide) (by norm_num) (by norm_num)
theorem massAt27 : (2457899262/128000000) ≤ thetaSum 27 ∧ thetaSum 27 ≤ (2464141140/128000000) := by
  exact skipComposite 26 _ _ massAt26 (by decide)
theorem stepAt27 : (-5157184/1000000000) ≤ stepH 27 ∧ stepH 27 ≤ (-5124932/1000000000) := by
  exact stepBracket 27 _ _ (-5157184/1000000000) (-5124932/1000000000) massAt27 (by decide) (by norm_num) (by norm_num)
theorem massAt28 : (2457899262/128000000) ≤ thetaSum 28 ∧ thetaSum 28 ≤ (2464141140/128000000) := by
  exact skipComposite 27 _ _ massAt27 (by decide)
theorem stepAt28 : (-5417280/1000000000) ≤ stepH 28 ∧ stepH 28 ≤ (-5387252/1000000000) := by
  exact stepBracket 28 _ _ (-5417280/1000000000) (-5387252/1000000000) massAt28 (by decide) (by norm_num) (by norm_num)
theorem massAt29 : (2888343549/128000000) ≤ thetaSum 29 ∧ thetaSum 29 ≤ (2895279196/128000000) := by
  exact addPrime 28 621 _ _ (2888343549/128000000) (2895279196/128000000) massAt28 (by decide) (by rw [show (621:ℕ) = 200*3+21 by decide, pow_add, pow_mul]; norm_num) (by rw [show (621+1:ℕ) = 200*3+22 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt29 : (-3698171/1000000000) ≤ stepH 29 ∧ stepH 29 ≤ (-3667029/1000000000) := by
  exact stepBracket 29 _ _ (-3698171/1000000000) (-3667029/1000000000) massAt29 (by decide) (by norm_num) (by norm_num)
theorem massAt30 : (2888343549/128000000) ≤ thetaSum 30 ∧ thetaSum 30 ≤ (2895279196/128000000) := by
  exact skipComposite 29 _ _ massAt29 (by decide)
theorem stepAt30 : (-3997213/1000000000) ≤ stepH 30 ∧ stepH 30 ≤ (-3968081/1000000000) := by
  exact stepBracket 30 _ _ (-3997213/1000000000) (-3968081/1000000000) massAt30 (by decide) (by norm_num) (by norm_num)
theorem massAt31 : (3327798747/128000000) ≤ thetaSum 31 ∧ thetaSum 31 ≤ (3335428176/128000000) := by
  exact addPrime 30 634 _ _ (3327798747/128000000) (3335428176/128000000) massAt30 (by decide) (by rw [show (634:ℕ) = 200*3+34 by decide, pow_add, pow_mul]; norm_num) (by rw [show (634+1:ℕ) = 200*3+35 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt31 : (-2520954/1000000000) ≤ stepH 31 ∧ stepH 31 ≤ (-2490910/1000000000) := by
  exact stepBracket 31 _ _ (-2520954/1000000000) (-2490910/1000000000) massAt31 (by decide) (by norm_num) (by norm_num)
theorem massAt32 : (3327798747/128000000) ≤ thetaSum 32 ∧ thetaSum 32 ≤ (3335428176/128000000) := by
  exact skipComposite 31 _ _ massAt31 (by decide)
theorem stepAt32 : (-2841654/1000000000) ≤ stepH 32 ∧ stepH 32 ≤ (-2813431/1000000000) := by
  exact stepBracket 32 _ _ (-2841654/1000000000) (-2813431/1000000000) massAt32 (by decide) (by norm_num) (by norm_num)
theorem massAt33 : (3327798747/128000000) ≤ thetaSum 33 ∧ thetaSum 33 ≤ (3335428176/128000000) := by
  exact skipComposite 32 _ _ massAt32 (by decide)
theorem stepAt33 : (-3120131/1000000000) ≤ stepH 33 ∧ stepH 33 ≤ (-3093568/1000000000) := by
  exact stepBracket 33 _ _ (-3120131/1000000000) (-3093568/1000000000) massAt33 (by decide) (by norm_num) (by norm_num)
theorem massAt34 : (3327798747/128000000) ≤ thetaSum 34 ∧ thetaSum 34 ≤ (3335428176/128000000) := by
  exact skipComposite 33 _ _ massAt33 (by decide)
theorem stepAt34 : (-3362006/1000000000) ≤ stepH 34 ∧ stepH 34 ≤ (-3336961/1000000000) := by
  exact stepBracket 34 _ _ (-3362006/1000000000) (-3336961/1000000000) massAt34 (by decide) (by norm_num) (by norm_num)
theorem massAt35 : (3327798747/128000000) ≤ thetaSum 35 ∧ thetaSum 35 ≤ (3335428176/128000000) := by
  exact skipComposite 34 _ _ massAt34 (by decide)
theorem stepAt35 : (-3572053/1000000000) ≤ stepH 35 ∧ stepH 35 ≤ (-3548399/1000000000) := by
  exact stepBracket 35 _ _ (-3572053/1000000000) (-3548399/1000000000) massAt35 (by decide) (by norm_num) (by norm_num)
theorem massAt36 : (3327798747/128000000) ≤ thetaSum 36 ∧ thetaSum 36 ≤ (3335428176/128000000) := by
  exact skipComposite 35 _ _ massAt35 (by decide)
theorem stepAt36 : (-3754344/1000000000) ≤ stepH 36 ∧ stepH 36 ≤ (-3731969/1000000000) := by
  exact stepBracket 36 _ _ (-3754344/1000000000) (-3731969/1000000000) massAt36 (by decide) (by norm_num) (by norm_num)
theorem massAt37 : (3789434649/128000000) ≤ thetaSum 37 ∧ thetaSum 37 ≤ (3797757892/128000000) := by
  exact addPrime 36 666 _ _ (3789434649/128000000) (3797757892/128000000) massAt36 (by decide) (by rw [show (666:ℕ) = 200*3+66 by decide, pow_add, pow_mul]; norm_num) (by rw [show (666+1:ℕ) = 200*3+67 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt37 : (-2629816/1000000000) ≤ stepH 37 ∧ stepH 37 ≤ (-2606691/1000000000) := by
  exact stepBracket 37 _ _ (-2629816/1000000000) (-2606691/1000000000) massAt37 (by decide) (by norm_num) (by norm_num)
theorem massAt38 : (3789434649/128000000) ≤ thetaSum 38 ∧ thetaSum 38 ≤ (3797757892/128000000) := by
  exact skipComposite 37 _ _ massAt37 (by decide)
theorem stepAt38 : (-2832336/1000000000) ≤ stepH 38 ∧ stepH 38 ≤ (-2810396/1000000000) := by
  exact stepBracket 38 _ _ (-2832336/1000000000) (-2810396/1000000000) massAt38 (by decide) (by norm_num) (by norm_num)
theorem massAt39 : (3789434649/128000000) ≤ thetaSum 39 ∧ thetaSum 39 ≤ (3797757892/128000000) := by
  exact skipComposite 38 _ _ massAt38 (by decide)
theorem stepAt39 : (-3011232/1000000000) ≤ stepH 39 ∧ stepH 39 ≤ (-2990389/1000000000) := by
  exact stepBracket 39 _ _ (-3011232/1000000000) (-2990389/1000000000) massAt39 (by decide) (by norm_num) (by norm_num)
theorem massAt40 : (3789434649/128000000) ≤ thetaSum 40 ∧ thetaSum 40 ≤ (3797757892/128000000) := by
  exact skipComposite 39 _ _ massAt39 (by decide)
theorem stepAt40 : (-3169221/1000000000) ≤ stepH 40 ∧ stepH 40 ≤ (-3149395/1000000000) := by
  exact stepBracket 40 _ _ (-3169221/1000000000) (-3149395/1000000000) massAt40 (by decide) (by norm_num) (by norm_num)
theorem massAt41 : (4264240344/128000000) ≤ thetaSum 41 ∧ thetaSum 41 ≤ (4273257420/128000000) := by
  exact addPrime 40 685 _ _ (4264240344/128000000) (4273257420/128000000) massAt40 (by decide) (by rw [show (685:ℕ) = 200*3+85 by decide, pow_add, pow_mul]; norm_num) (by rw [show (685+1:ℕ) = 200*3+86 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt41 : (-2231598/1000000000) ≤ stepH 41 ∧ stepH 41 ≤ (-2211142/1000000000) := by
  exact stepBracket 41 _ _ (-2231598/1000000000) (-2211142/1000000000) massAt41 (by decide) (by norm_num) (by norm_num)
theorem massAt42 : (4264240344/128000000) ≤ thetaSum 42 ∧ thetaSum 42 ≤ (4273257420/128000000) := by
  exact skipComposite 41 _ _ massAt41 (by decide)
theorem stepAt42 : (-2404658/1000000000) ≤ stepH 42 ∧ stepH 42 ≤ (-2385154/1000000000) := by
  exact stepBracket 42 _ _ (-2404658/1000000000) (-2385154/1000000000) massAt42 (by decide) (by norm_num) (by norm_num)
theorem massAt43 : (4745284362/128000000) ≤ thetaSum 43 ∧ thetaSum 43 ≤ (4754995280/128000000) := by
  exact addPrime 42 694 _ _ (4745284362/128000000) (4754995280/128000000) massAt42 (by decide) (by rw [show (694:ℕ) = 200*3+94 by decide, pow_add, pow_mul]; norm_num) (by rw [show (694+1:ℕ) = 200*3+95 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt43 : (-1566456/1000000000) ≤ stepH 43 ∧ stepH 43 ≤ (-1546405/1000000000) := by
  exact stepBracket 43 _ _ (-1566456/1000000000) (-1546405/1000000000) massAt43 (by decide) (by norm_num) (by norm_num)
end WardShell
