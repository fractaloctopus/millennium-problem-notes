import Witness
namespace WardShell
theorem massAt44 : (4745284362/128000000) ≤ thetaSum 44 ∧ thetaSum 44 ≤ (4754995280/128000000) := by
  exact skipComposite 43 _ _ massAt43 (by decide)
theorem massAt45 : (4745284362/128000000) ≤ thetaSum 45 ∧ thetaSum 45 ≤ (4754995280/128000000) := by
  exact skipComposite 44 _ _ massAt44 (by decide)
theorem massAt46 : (4745284362/128000000) ≤ thetaSum 46 ∧ thetaSum 46 ≤ (4754995280/128000000) := by
  exact skipComposite 45 _ _ massAt45 (by decide)
theorem massAt47 : (5237418732/128000000) ≤ thetaSum 47 ∧ thetaSum 47 ≤ (5247823508/128000000) := by
  exact addPrime 46 710 _ _ (5237418732/128000000) (5247823508/128000000) massAt46 (by decide) (by rw [show (710:ℕ) = 200*3+110 by decide, pow_add, pow_mul]; norm_num) (by rw [show (710+1:ℕ) = 200*3+111 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt48 : (5237418732/128000000) ≤ thetaSum 48 ∧ thetaSum 48 ≤ (5247823508/128000000) := by
  exact skipComposite 47 _ _ massAt47 (by decide)
theorem massAt49 : (5237418732/128000000) ≤ thetaSum 49 ∧ thetaSum 49 ≤ (5247823508/128000000) := by
  exact skipComposite 48 _ _ massAt48 (by decide)
theorem massAt50 : (5237418732/128000000) ≤ thetaSum 50 ∧ thetaSum 50 ≤ (5247823508/128000000) := by
  exact skipComposite 49 _ _ massAt49 (by decide)
theorem massAt51 : (5237418732/128000000) ≤ thetaSum 51 ∧ thetaSum 51 ≤ (5247823508/128000000) := by
  exact skipComposite 50 _ _ massAt50 (by decide)
theorem massAt52 : (5237418732/128000000) ≤ thetaSum 52 ∧ thetaSum 52 ≤ (5247823508/128000000) := by
  exact skipComposite 51 _ _ massAt51 (by decide)
theorem massAt53 : (5745495483/128000000) ≤ thetaSum 53 ∧ thetaSum 53 ≤ (5756594140/128000000) := by
  exact addPrime 52 733 _ _ (5745495483/128000000) (5756594140/128000000) massAt52 (by decide) (by rw [show (733:ℕ) = 200*3+133 by decide, pow_add, pow_mul]; norm_num) (by rw [show (733+1:ℕ) = 200*3+134 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt54 : (5745495483/128000000) ≤ thetaSum 54 ∧ thetaSum 54 ≤ (5756594140/128000000) := by
  exact skipComposite 53 _ _ massAt53 (by decide)
theorem massAt55 : (5745495483/128000000) ≤ thetaSum 55 ∧ thetaSum 55 ≤ (5756594140/128000000) := by
  exact skipComposite 54 _ _ massAt54 (by decide)
theorem massAt56 : (5745495483/128000000) ≤ thetaSum 56 ∧ thetaSum 56 ≤ (5756594140/128000000) := by
  exact skipComposite 55 _ _ massAt55 (by decide)
theorem massAt57 : (5745495483/128000000) ≤ thetaSum 57 ∧ thetaSum 57 ≤ (5756594140/128000000) := by
  exact skipComposite 56 _ _ massAt56 (by decide)
theorem massAt58 : (5745495483/128000000) ≤ thetaSum 58 ∧ thetaSum 58 ≤ (5756594140/128000000) := by
  exact skipComposite 57 _ _ massAt57 (by decide)
theorem massAt59 : (6266742027/128000000) ≤ thetaSum 59 ∧ thetaSum 59 ≤ (6278534584/128000000) := by
  exact addPrime 58 752 _ _ (6266742027/128000000) (6278534584/128000000) massAt58 (by decide) (by rw [show (752:ℕ) = 200*3+152 by decide, pow_add, pow_mul]; norm_num) (by rw [show (752+1:ℕ) = 200*3+153 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt60 : (6266742027/128000000) ≤ thetaSum 60 ∧ thetaSum 60 ≤ (6278534584/128000000) := by
  exact skipComposite 59 _ _ massAt59 (by decide)
theorem massAt61 : (6792840600/128000000) ≤ thetaSum 61 ∧ thetaSum 61 ≤ (6805327064/128000000) := by
  exact addPrime 60 759 _ _ (6792840600/128000000) (6805327064/128000000) massAt60 (by decide) (by rw [show (759:ℕ) = 200*3+159 by decide, pow_add, pow_mul]; norm_num) (by rw [show (759+1:ℕ) = 200*3+160 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt62 : (6792840600/128000000) ≤ thetaSum 62 ∧ thetaSum 62 ≤ (6805327064/128000000) := by
  exact skipComposite 61 _ _ massAt61 (by decide)
theorem massAt63 : (6792840600/128000000) ≤ thetaSum 63 ∧ thetaSum 63 ≤ (6805327064/128000000) := by
  exact skipComposite 62 _ _ massAt62 (by decide)
theorem massAt64 : (6792840600/128000000) ≤ thetaSum 64 ∧ thetaSum 64 ≤ (6805327064/128000000) := by
  exact skipComposite 63 _ _ massAt63 (by decide)
theorem massAt65 : (6792840600/128000000) ≤ thetaSum 65 ∧ thetaSum 65 ≤ (6805327064/128000000) := by
  exact skipComposite 64 _ _ massAt64 (by decide)
theorem massAt66 : (6792840600/128000000) ≤ thetaSum 66 ∧ thetaSum 66 ≤ (6805327064/128000000) := by
  exact skipComposite 65 _ _ massAt65 (by decide)
theorem massAt67 : (7330722672/128000000) ≤ thetaSum 67 ∧ thetaSum 67 ≤ (7343903060/128000000) := by
  exact addPrime 66 776 _ _ (7330722672/128000000) (7343903060/128000000) massAt66 (by decide) (by rw [show (776:ℕ) = 200*3+176 by decide, pow_add, pow_mul]; norm_num) (by rw [show (776+1:ℕ) = 200*3+177 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt68 : (7330722672/128000000) ≤ thetaSum 68 ∧ thetaSum 68 ≤ (7343903060/128000000) := by
  exact skipComposite 67 _ _ massAt67 (by decide)
theorem massAt69 : (7330722672/128000000) ≤ thetaSum 69 ∧ thetaSum 69 ≤ (7343903060/128000000) := by
  exact skipComposite 68 _ _ massAt68 (by decide)
theorem massAt70 : (7330722672/128000000) ≤ thetaSum 70 ∧ thetaSum 70 ≤ (7343903060/128000000) := by
  exact skipComposite 69 _ _ massAt69 (by decide)
theorem massAt71 : (7876229361/128000000) ≤ thetaSum 71 ∧ thetaSum 71 ≤ (7890103684/128000000) := by
  exact addPrime 70 787 _ _ (7876229361/128000000) (7890103684/128000000) massAt70 (by decide) (by rw [show (787:ℕ) = 200*3+187 by decide, pow_add, pow_mul]; norm_num) (by rw [show (787+1:ℕ) = 200*3+188 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt72 : (7876229361/128000000) ≤ thetaSum 72 ∧ thetaSum 72 ≤ (7890103684/128000000) := by
  exact skipComposite 71 _ _ massAt71 (by decide)
theorem massAt73 : (8425201785/128000000) ≤ thetaSum 73 ∧ thetaSum 73 ≤ (8439770048/128000000) := by
  exact addPrime 72 792 _ _ (8425201785/128000000) (8439770048/128000000) massAt72 (by decide) (by rw [show (792:ℕ) = 200*3+192 by decide, pow_add, pow_mul]; norm_num) (by rw [show (792+1:ℕ) = 200*3+193 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt74 : (8425201785/128000000) ≤ thetaSum 74 ∧ thetaSum 74 ≤ (8439770048/128000000) := by
  exact skipComposite 73 _ _ massAt73 (by decide)
theorem massAt75 : (8425201785/128000000) ≤ thetaSum 75 ∧ thetaSum 75 ≤ (8439770048/128000000) := by
  exact skipComposite 74 _ _ massAt74 (by decide)
theorem massAt76 : (8425201785/128000000) ≤ thetaSum 76 ∧ thetaSum 76 ≤ (8439770048/128000000) := by
  exact skipComposite 75 _ _ massAt75 (by decide)
theorem massAt77 : (8425201785/128000000) ≤ thetaSum 77 ∧ thetaSum 77 ≤ (8439770048/128000000) := by
  exact skipComposite 76 _ _ massAt76 (by decide)
theorem massAt78 : (8425201785/128000000) ≤ thetaSum 78 ∧ thetaSum 78 ≤ (8439770048/128000000) := by
  exact skipComposite 77 _ _ massAt77 (by decide)
theorem massAt79 : (8983878267/128000000) ≤ thetaSum 79 ∧ thetaSum 79 ≤ (8999140484/128000000) := by
  exact addPrime 78 806 _ _ (8983878267/128000000) (8999140484/128000000) massAt78 (by decide) (by rw [show (806:ℕ) = 200*4+6 by decide, pow_add, pow_mul]; norm_num) (by rw [show (806+1:ℕ) = 200*4+7 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt80 : (8983878267/128000000) ≤ thetaSum 80 ∧ thetaSum 80 ≤ (8999140484/128000000) := by
  exact skipComposite 79 _ _ massAt79 (by decide)
theorem massAt81 : (8983878267/128000000) ≤ thetaSum 81 ∧ thetaSum 81 ≤ (8999140484/128000000) := by
  exact skipComposite 80 _ _ massAt80 (by decide)
theorem massAt82 : (8983878267/128000000) ≤ thetaSum 82 ∧ thetaSum 82 ≤ (8999140484/128000000) := by
  exact skipComposite 81 _ _ massAt81 (by decide)
theorem massAt83 : (9549486219/128000000) ≤ thetaSum 83 ∧ thetaSum 83 ≤ (9565442400/128000000) := by
  exact addPrime 82 816 _ _ (9549486219/128000000) (9565442400/128000000) massAt82 (by decide) (by rw [show (816:ℕ) = 200*4+16 by decide, pow_add, pow_mul]; norm_num) (by rw [show (816+1:ℕ) = 200*4+17 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt84 : (9549486219/128000000) ≤ thetaSum 84 ∧ thetaSum 84 ≤ (9565442400/128000000) := by
  exact skipComposite 83 _ _ massAt83 (by decide)
theorem massAt85 : (9549486219/128000000) ≤ thetaSum 85 ∧ thetaSum 85 ≤ (9565442400/128000000) := by
  exact skipComposite 84 _ _ massAt84 (by decide)
theorem massAt86 : (9549486219/128000000) ≤ thetaSum 86 ∧ thetaSum 86 ≤ (9565442400/128000000) := by
  exact skipComposite 85 _ _ massAt85 (by decide)
theorem massAt87 : (9549486219/128000000) ≤ thetaSum 87 ∧ thetaSum 87 ≤ (9565442400/128000000) := by
  exact skipComposite 86 _ _ massAt86 (by decide)
theorem massAt88 : (9549486219/128000000) ≤ thetaSum 88 ∧ thetaSum 88 ≤ (9565442400/128000000) := by
  exact skipComposite 87 _ _ massAt87 (by decide)
theorem massAt89 : (10123411935/128000000) ≤ thetaSum 89 ∧ thetaSum 89 ≤ (10140062092/128000000) := by
  exact addPrime 88 828 _ _ (10123411935/128000000) (10140062092/128000000) massAt88 (by decide) (by rw [show (828:ℕ) = 200*4+28 by decide, pow_add, pow_mul]; norm_num) (by rw [show (828+1:ℕ) = 200*4+29 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt90 : (10123411935/128000000) ≤ thetaSum 90 ∧ thetaSum 90 ≤ (10140062092/128000000) := by
  exact skipComposite 89 _ _ massAt89 (by decide)
theorem massAt91 : (10123411935/128000000) ≤ thetaSum 91 ∧ thetaSum 91 ≤ (10140062092/128000000) := by
  exact skipComposite 90 _ _ massAt90 (by decide)
theorem massAt92 : (10123411935/128000000) ≤ thetaSum 92 ∧ thetaSum 92 ≤ (10140062092/128000000) := by
  exact skipComposite 91 _ _ massAt91 (by decide)
theorem massAt93 : (10123411935/128000000) ≤ thetaSum 93 ∧ thetaSum 93 ≤ (10140062092/128000000) := by
  exact skipComposite 92 _ _ massAt92 (by decide)
theorem massAt94 : (10123411935/128000000) ≤ thetaSum 94 ∧ thetaSum 94 ≤ (10140062092/128000000) := by
  exact skipComposite 93 _ _ massAt93 (by decide)
theorem massAt95 : (10123411935/128000000) ≤ thetaSum 95 ∧ thetaSum 95 ≤ (10140062092/128000000) := by
  exact skipComposite 94 _ _ massAt94 (by decide)
theorem massAt96 : (10123411935/128000000) ≤ thetaSum 96 ∧ thetaSum 96 ≤ (10140062092/128000000) := by
  exact skipComposite 95 _ _ massAt95 (by decide)
theorem massAt97 : (10708428003/128000000) ≤ thetaSum 97 ∧ thetaSum 97 ≤ (10725772152/128000000) := by
  exact addPrime 96 844 _ _ (10708428003/128000000) (10725772152/128000000) massAt96 (by decide) (by rw [show (844:ℕ) = 200*4+44 by decide, pow_add, pow_mul]; norm_num) (by rw [show (844+1:ℕ) = 200*4+45 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt98 : (10708428003/128000000) ≤ thetaSum 98 ∧ thetaSum 98 ≤ (10725772152/128000000) := by
  exact skipComposite 97 _ _ massAt97 (by decide)
theorem massAt99 : (10708428003/128000000) ≤ thetaSum 99 ∧ thetaSum 99 ≤ (10725772152/128000000) := by
  exact skipComposite 98 _ _ massAt98 (by decide)
theorem massAt100 : (10708428003/128000000) ≤ thetaSum 100 ∧ thetaSum 100 ≤ (10725772152/128000000) := by
  exact skipComposite 99 _ _ massAt99 (by decide)
theorem massAt101 : (11298989247/128000000) ≤ thetaSum 101 ∧ thetaSum 101 ≤ (11317027396/128000000) := by
  exact addPrime 100 852 _ _ (11298989247/128000000) (11317027396/128000000) massAt100 (by decide) (by rw [show (852:ℕ) = 200*4+52 by decide, pow_add, pow_mul]; norm_num) (by rw [show (852+1:ℕ) = 200*4+53 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt102 : (11298989247/128000000) ≤ thetaSum 102 ∧ thetaSum 102 ≤ (11317027396/128000000) := by
  exact skipComposite 101 _ _ massAt101 (by decide)
theorem massAt103 : (11891629932/128000000) ≤ thetaSum 103 ∧ thetaSum 103 ≤ (11910362084/128000000) := by
  exact addPrime 102 855 _ _ (11891629932/128000000) (11910362084/128000000) massAt102 (by decide) (by rw [show (855:ℕ) = 200*4+55 by decide, pow_add, pow_mul]; norm_num) (by rw [show (855+1:ℕ) = 200*4+56 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt104 : (11891629932/128000000) ≤ thetaSum 104 ∧ thetaSum 104 ≤ (11910362084/128000000) := by
  exact skipComposite 103 _ _ massAt103 (by decide)
theorem massAt105 : (11891629932/128000000) ≤ thetaSum 105 ∧ thetaSum 105 ≤ (11910362084/128000000) := by
  exact skipComposite 104 _ _ massAt104 (by decide)
theorem massAt106 : (11891629932/128000000) ≤ thetaSum 106 ∧ thetaSum 106 ≤ (11910362084/128000000) := by
  exact skipComposite 105 _ _ massAt105 (by decide)
theorem massAt107 : (12489122646/128000000) ≤ thetaSum 107 ∧ thetaSum 107 ≤ (12508548808/128000000) := by
  exact addPrime 106 862 _ _ (12489122646/128000000) (12508548808/128000000) massAt106 (by decide) (by rw [show (862:ℕ) = 200*4+62 by decide, pow_add, pow_mul]; norm_num) (by rw [show (862+1:ℕ) = 200*4+63 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt108 : (12489122646/128000000) ≤ thetaSum 108 ∧ thetaSum 108 ≤ (12508548808/128000000) := by
  exact skipComposite 107 _ _ massAt107 (by decide)
theorem massAt109 : (13089387948/128000000) ≤ thetaSum 109 ∧ thetaSum 109 ≤ (13109508124/128000000) := by
  exact addPrime 108 866 _ _ (13089387948/128000000) (13109508124/128000000) massAt108 (by decide) (by rw [show (866:ℕ) = 200*4+66 by decide, pow_add, pow_mul]; norm_num) (by rw [show (866+1:ℕ) = 200*4+67 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem massAt110 : (13089387948/128000000) ≤ thetaSum 110 ∧ thetaSum 110 ≤ (13109508124/128000000) := by
  exact skipComposite 109 _ _ massAt109 (by decide)
theorem massAt111 : (13089387948/128000000) ≤ thetaSum 111 ∧ thetaSum 111 ≤ (13109508124/128000000) := by
  exact skipComposite 110 _ _ massAt110 (by decide)
theorem massAt112 : (13089387948/128000000) ≤ thetaSum 112 ∧ thetaSum 112 ≤ (13109508124/128000000) := by
  exact skipComposite 111 _ _ massAt111 (by decide)
theorem massAt113 : (13693812132/128000000) ≤ thetaSum 113 ∧ thetaSum 113 ≤ (13714626328/128000000) := by
  exact addPrime 112 872 _ _ (13693812132/128000000) (13714626328/128000000) massAt112 (by decide) (by rw [show (872:ℕ) = 200*4+72 by decide, pow_add, pow_mul]; norm_num) (by rw [show (872+1:ℕ) = 200*4+73 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt113 : (-233547/1000000000) ≤ stepH 113 ∧ stepH 113 ≤ (-227234/1000000000) := by
  exact stepBracket 113 _ _ (-233547/1000000000) (-227234/1000000000) massAt113 (by decide) (by norm_num) (by norm_num)
theorem massAt114 : (13693812132/128000000) ≤ thetaSum 114 ∧ thetaSum 114 ≤ (13714626328/128000000) := by
  exact skipComposite 113 _ _ massAt113 (by decide)
theorem massAt115 : (13693812132/128000000) ≤ thetaSum 115 ∧ thetaSum 115 ≤ (13714626328/128000000) := by
  exact skipComposite 114 _ _ massAt114 (by decide)
theorem massAt116 : (13693812132/128000000) ≤ thetaSum 116 ∧ thetaSum 116 ≤ (13714626328/128000000) := by
  exact skipComposite 115 _ _ massAt115 (by decide)
theorem massAt117 : (13693812132/128000000) ≤ thetaSum 117 ∧ thetaSum 117 ≤ (13714626328/128000000) := by
  exact skipComposite 116 _ _ massAt116 (by decide)
theorem massAt118 : (13693812132/128000000) ≤ thetaSum 118 ∧ thetaSum 118 ≤ (13714626328/128000000) := by
  exact skipComposite 117 _ _ massAt117 (by decide)
theorem massAt119 : (13693812132/128000000) ≤ thetaSum 119 ∧ thetaSum 119 ≤ (13714626328/128000000) := by
  exact skipComposite 118 _ _ massAt118 (by decide)
theorem massAt120 : (13693812132/128000000) ≤ thetaSum 120 ∧ thetaSum 120 ≤ (13714626328/128000000) := by
  exact skipComposite 119 _ _ massAt119 (by decide)
theorem massAt121 : (13693812132/128000000) ≤ thetaSum 121 ∧ thetaSum 121 ≤ (13714626328/128000000) := by
  exact skipComposite 120 _ _ massAt120 (by decide)
theorem massAt122 : (13693812132/128000000) ≤ thetaSum 122 ∧ thetaSum 122 ≤ (13714626328/128000000) := by
  exact skipComposite 121 _ _ massAt121 (by decide)
theorem massAt123 : (13693812132/128000000) ≤ thetaSum 123 ∧ thetaSum 123 ≤ (13714626328/128000000) := by
  exact skipComposite 122 _ _ massAt122 (by decide)
theorem massAt124 : (13693812132/128000000) ≤ thetaSum 124 ∧ thetaSum 124 ≤ (13714626328/128000000) := by
  exact skipComposite 123 _ _ massAt123 (by decide)
theorem massAt125 : (13693812132/128000000) ≤ thetaSum 125 ∧ thetaSum 125 ≤ (13714626328/128000000) := by
  exact skipComposite 124 _ _ massAt124 (by decide)
theorem massAt126 : (13693812132/128000000) ≤ thetaSum 126 ∧ thetaSum 126 ≤ (13714626328/128000000) := by
  exact skipComposite 125 _ _ massAt125 (by decide)
theorem massAt127 : (14313485550/128000000) ≤ thetaSum 127 ∧ thetaSum 127 ≤ (14334993788/128000000) := by
  exact addPrime 126 894 _ _ (14313485550/128000000) (14334993788/128000000) massAt126 (by decide) (by rw [show (894:ℕ) = 200*4+94 by decide, pow_add, pow_mul]; norm_num) (by rw [show (894+1:ℕ) = 200*4+95 by decide, pow_add, pow_mul]; norm_num) (by norm_num) (by norm_num)
theorem stepAt127 : (-466779/1000000000) ≤ stepH 127 ∧ stepH 127 ≤ (-461609/1000000000) := by
  exact stepBracket 127 _ _ (-466779/1000000000) (-461609/1000000000) massAt127 (by decide) (by norm_num) (by norm_num)
theorem retainedNegative : block 113 14 < 0 := by
  have a := stepAt113
  have b := stepAt127
  have h : (stepH 113)^2 < (stepH 127)^2 := by
    have ha : |stepH 113| < 3/10000 := abs_lt.mpr ⟨by linarith [a.1],by linarith [a.2]⟩
    have hb : 3/10000 < |stepH 127| := by linarith [neg_le_abs (stepH 127),b.2]
    simpa only [sq_abs] using pow_lt_pow_left₀ (ha.trans hb) (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  unfold block
  rw [windowBudget]
  exact lt_of_le_of_lt (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sub_neg.mpr h)
theorem threeWays : block 113 14 < 0 ∧ 0 < control 113 14 ∧ fresh 113 14 < 0 := by
  exact ⟨retainedNegative,positiveControl,freshStrict _ _ (by decide)⟩
end WardShell
