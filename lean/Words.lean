import Witness
namespace BMV55

/-- Sum of all words with the specified ordered multiplicities. The recursion
separates words according to their first letter. The axes include the empty word. -/
def wordSum {R : Type*} [Semiring R] (a b : R) : Nat → Nat → R
  | 0, m => b^m
  | n+1, 0 => a^(n+1)
  | n+1, m+1 => a*wordSum a b n (m+1) + b*wordSum a b (n+1) m

theorem map_wordSum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a b : R) :
    ∀ n m, f (wordSum a b n m) = wordSum (f a) (f b) n m
  | 0, m => by simp [wordSum]
  | n+1, 0 => by simp [wordSum]
  | n+1, m+1 => by
    simp only [wordSum, map_add, map_mul, map_wordSum f a b n (m+1),
      map_wordSum f a b (n+1) m]


private theorem cell0_0_0 : wordSum A B0 0 0 = !![1,0,0; 0,1,0; 0,0,1] := by
  rw [wordSum]
  decide

private theorem cell0_0_1 : wordSum A B0 0 1 = !![5,0,5; 0,5,0; 5,0,5] := by
  rw [wordSum]
  decide

private theorem cell0_0_2 : wordSum A B0 0 2 = !![50,0,50; 0,25,0; 50,0,50] := by
  rw [wordSum]
  decide

private theorem cell0_0_3 : wordSum A B0 0 3 = !![500,0,500; 0,125,0; 500,0,500] := by
  rw [wordSum]
  decide

private theorem cell0_0_4 : wordSum A B0 0 4 = !![5000,0,5000; 0,625,0; 5000,0,5000] := by
  rw [wordSum]
  decide

private theorem cell0_0_5 : wordSum A B0 0 5 = !![50000,0,50000; 0,3125,0; 50000,0,50000] := by
  rw [wordSum]
  decide

private theorem cell0_1_0 : wordSum A B0 1 0 = !![0,0,0; 0,16,0; 0,0,25] := by
  rw [wordSum]
  decide

private theorem cell0_1_1 : wordSum A B0 1 1 = !![0,0,125; 0,160,0; 125,0,250] := by
  rw [wordSum, cell0_0_1, cell0_1_0]
  decide

private theorem cell0_1_2 : wordSum A B0 1 2 = !![625,0,1875; 0,1200,0; 1875,0,3125] := by
  rw [wordSum, cell0_0_2, cell0_1_1]
  decide

private theorem cell0_1_3 : wordSum A B0 1 3 = !![12500,0,25000; 0,8000,0; 25000,0,37500] := by
  rw [wordSum, cell0_0_3, cell0_1_2]
  decide

private theorem cell0_1_4 : wordSum A B0 1 4 = !![187500,0,312500; 0,50000,0; 312500,0,437500] := by
  rw [wordSum, cell0_0_4, cell0_1_3]
  decide

private theorem cell0_1_5 : wordSum A B0 1 5 = !![2500000,0,3750000; 0,300000,0; 3750000,0,5000000] := by
  rw [wordSum, cell0_0_5, cell0_1_4]
  decide

private theorem cell0_2_0 : wordSum A B0 2 0 = !![0,0,0; 0,256,0; 0,0,625] := by
  rw [wordSum]
  decide

private theorem cell0_2_1 : wordSum A B0 2 1 = !![0,0,3125; 0,3840,0; 3125,0,9375] := by
  rw [wordSum, cell0_1_1, cell0_2_0]
  decide

private theorem cell0_2_2 : wordSum A B0 2 2 = !![15625,0,62500; 0,38400,0; 62500,0,140625] := by
  rw [wordSum, cell0_1_2, cell0_2_1]
  decide

private theorem cell0_2_3 : wordSum A B0 2 3 = !![390625,0,1015625; 0,320000,0; 1015625,0,1953125] := by
  rw [wordSum, cell0_1_3, cell0_2_2]
  decide

private theorem cell0_2_4 : wordSum A B0 2 4 = !![7031250,0,14843750; 0,2400000,0; 14843750,0,25781250] := by
  rw [wordSum, cell0_1_4, cell0_2_3]
  decide

private theorem cell0_2_5 : wordSum A B0 2 5 = !![109375000,0,203125000; 0,16800000,0; 203125000,0,328125000] := by
  rw [wordSum, cell0_1_5, cell0_2_4]
  decide

private theorem cell0_3_0 : wordSum A B0 3 0 = !![0,0,0; 0,4096,0; 0,0,15625] := by
  rw [wordSum]
  decide

private theorem cell0_3_1 : wordSum A B0 3 1 = !![0,0,78125; 0,81920,0; 78125,0,312500] := by
  rw [wordSum, cell0_2_1, cell0_3_0]
  decide

private theorem cell0_3_2 : wordSum A B0 3 2 = !![390625,0,1953125; 0,1024000,0; 1953125,0,5468750] := by
  rw [wordSum, cell0_2_2, cell0_3_1]
  decide

private theorem cell0_3_3 : wordSum A B0 3 3 = !![11718750,0,37109375; 0,10240000,0; 37109375,0,85937500] := by
  rw [wordSum, cell0_2_3, cell0_3_2]
  decide

private theorem cell0_3_4 : wordSum A B0 3 4 = !![244140625,0,615234375; 0,89600000,0; 615234375,0,1259765625] := by
  rw [wordSum, cell0_2_4, cell0_3_3]
  decide

private theorem cell0_3_5 : wordSum A B0 3 5 = !![4296875000,0,9375000000; 0,716800000,0; 9375000000,0,17578125000] := by
  rw [wordSum, cell0_2_5, cell0_3_4]
  decide

private theorem cell0_4_0 : wordSum A B0 4 0 = !![0,0,0; 0,65536,0; 0,0,390625] := by
  rw [wordSum]
  decide

private theorem cell0_4_1 : wordSum A B0 4 1 = !![0,0,1953125; 0,1638400,0; 1953125,0,9765625] := by
  rw [wordSum, cell0_3_1, cell0_4_0]
  decide

private theorem cell0_4_2 : wordSum A B0 4 2 = !![9765625,0,58593750; 0,24576000,0; 58593750,0,195312500] := by
  rw [wordSum, cell0_3_2, cell0_4_1]
  decide

private theorem cell0_4_3 : wordSum A B0 4 3 = !![341796875,0,1269531250; 0,286720000,0; 1269531250,0,3417968750] := by
  rw [wordSum, cell0_3_3, cell0_4_2]
  decide

private theorem cell0_4_4 : wordSum A B0 4 4 = !![8056640625,0,23437500000; 0,2867200000,0; 23437500000,0,54931640625] := by
  rw [wordSum, cell0_3_4, cell0_4_3]
  decide

private theorem cell0_4_5 : wordSum A B0 4 5 = !![157470703125,0,391845703125; 0,25804800000,0; 391845703125,0,831298828125] := by
  rw [wordSum, cell0_3_5, cell0_4_4]
  decide

private theorem cell0_5_0 : wordSum A B0 5 0 = !![0,0,0; 0,1048576,0; 0,0,9765625] := by
  rw [wordSum]
  decide

private theorem cell0_5_1 : wordSum A B0 5 1 = !![0,0,48828125; 0,31457280,0; 48828125,0,292968750] := by
  rw [wordSum, cell0_4_1, cell0_5_0]
  decide

private theorem cell0_5_2 : wordSum A B0 5 2 = !![244140625,0,1708984375; 0,550502400,0; 1708984375,0,6591796875] := by
  rw [wordSum, cell0_4_2, cell0_5_1]
  decide

private theorem cell0_5_3 : wordSum A B0 5 3 = !![9765625000,0,41503906250; 0,7340032000,0; 41503906250,0,126953125000] := by
  rw [wordSum, cell0_4_3, cell0_5_2]
  decide

private theorem cell0_5_4 : wordSum A B0 5 4 = !![256347656250,0,842285156250; 0,82575360000,0; 842285156250,0,2215576171875] := by
  rw [wordSum, cell0_4_4, cell0_5_3]
  decide

private theorem cell0_5_5 : wordSum A B0 5 5 = !![5493164062500,0,15289306640625; 0,825753600000,0; 15289306640625,0,36071777343750] := by
  rw [wordSum, cell0_4_5, cell0_5_4]
  decide

theorem wordTrace0 : Matrix.trace (wordSum A B0 5 5) = 42390695006250 := by
  rw [cell0_5_5]
  decide

private theorem cell1_0_0 : wordSum A B1 0 0 = !![1,0,0; 0,1,0; 0,0,1] := by
  rw [wordSum]
  decide

private theorem cell1_0_1 : wordSum A B1 0 1 = !![5,4,0; 4,5,3; 0,3,5] := by
  rw [wordSum]
  decide

private theorem cell1_0_2 : wordSum A B1 0 2 = !![41,40,12; 40,50,30; 12,30,34] := by
  rw [wordSum]
  decide

private theorem cell1_0_3 : wordSum A B1 0 3 = !![365,400,180; 400,500,300; 180,300,260] := by
  rw [wordSum]
  decide

private theorem cell1_0_4 : wordSum A B1 0 4 = !![3425,4000,2100; 4000,5000,3000; 2100,3000,2200] := by
  rw [wordSum]
  decide

private theorem cell1_0_5 : wordSum A B1 0 5 = !![33125,40000,22500; 40000,50000,30000; 22500,30000,20000] := by
  rw [wordSum]
  decide

private theorem cell1_1_0 : wordSum A B1 1 0 = !![0,0,0; 0,16,0; 0,0,25] := by
  rw [wordSum]
  decide

private theorem cell1_1_1 : wordSum A B1 1 1 = !![0,64,0; 64,160,123; 0,123,250] := by
  rw [wordSum, cell1_0_1, cell1_1_0]
  decide

private theorem cell1_1_2 : wordSum A B1 1 2 = !![256,960,492; 960,2225,1845; 492,1845,2469] := by
  rw [wordSum, cell1_0_2, cell1_1_1]
  decide

private theorem cell1_1_3 : wordSum A B1 1 3 = !![5120,13700,9840; 13700,28500,23400; 9840,23400,24380] := by
  rw [wordSum, cell1_0_3, cell1_1_2]
  decide

private theorem cell1_1_4 : wordSum A B1 1 4 = !![80400,182500,142800; 182500,347500,277500; 142800,277500,247100] := by
  rw [wordSum, cell1_0_4, cell1_1_3]
  decide

private theorem cell1_1_5 : wordSum A B1 1 5 = !![1132000,2302500,1824000; 2302500,4100000,3180000; 1824000,3180000,2568000] := by
  rw [wordSum, cell1_0_5, cell1_1_4]
  decide

private theorem cell1_2_0 : wordSum A B1 2 0 = !![0,0,0; 0,256,0; 0,0,625] := by
  rw [wordSum]
  decide

private theorem cell1_2_1 : wordSum A B1 2 1 = !![0,1024,0; 1024,3840,3843; 0,3843,9375] := by
  rw [wordSum, cell1_1_1, cell1_2_0]
  decide

private theorem cell1_2_2 : wordSum A B1 2 2 = !![4096,20480,15372; 20480,70425,76860; 15372,76860,120129] := by
  rw [wordSum, cell1_1_2, cell1_2_1]
  decide

private theorem cell1_2_3 : wordSum A B1 2 3 = !![102400,384100,384300; 384100,1120625,1180575; 384300,1180575,1440725] := by
  rw [wordSum, cell1_1_3, cell1_2_2]
  decide

private theorem cell1_2_4 : wordSum A B1 2 4 = !![2048400,6403000,6643800; 6403000,16241250,16202250; 6643800,16202250,16922850] := by
  rw [wordSum, cell1_1_4, cell1_2_3]
  decide

private theorem cell1_2_5 : wordSum A B1 2 5 = !![35854000,96980000,98028000; 96980000,221025000,209235000; 98028000,209235000,197421000] := by
  rw [wordSum, cell1_1_5, cell1_2_4]
  decide

private theorem cell1_3_0 : wordSum A B1 3 0 = !![0,0,0; 0,4096,0; 0,0,15625] := by
  rw [wordSum]
  decide

private theorem cell1_3_1 : wordSum A B1 3 1 = !![0,16384,0; 16384,81920,108363; 0,108363,312500] := by
  rw [wordSum, cell1_2_1, cell1_3_0]
  decide

private theorem cell1_3_2 : wordSum A B1 3 2 = !![65536,409600,433452; 409600,1927025,2709075; 433452,2709075,4890814] := by
  rw [wordSum, cell1_2_2, cell1_3_1]
  decide

private theorem cell1_3_3 : wordSum A B1 3 3 = !![1966080,9756100,13003560; 9756100,37330750,48840825; 13003560,48840825,68599420] := by
  rw [wordSum, cell1_2_3, cell1_3_2]
  decide

private theorem cell1_3_4 : wordSum A B1 3 4 = !![48854800,198103500,260381100; 198103500,632060625,761252625; 260381100,761252625,912590825] := by
  rw [wordSum, cell1_2_4, cell1_3_3]
  decide

private theorem cell1_3_5 : wordSum A B1 3 5 = !![1036688000,3518760000,4346916000; 3518760000,9772875000,10933320000; 4346916000,10933320000,11782237000] := by
  rw [wordSum, cell1_2_5, cell1_3_4]
  decide

private theorem cell1_4_0 : wordSum A B1 4 0 = !![0,0,0; 0,65536,0; 0,0,390625] := by
  rw [wordSum]
  decide

private theorem cell1_4_1 : wordSum A B1 4 1 = !![0,262144,0; 262144,1638400,2905683; 0,2905683,9765625] := by
  rw [wordSum, cell1_3_1, cell1_4_0]
  decide

private theorem cell1_4_2 : wordSum A B1 4 2 = !![1048576,7864320,11622732; 7864320,48790025,87170490; 11622732,87170490,179815524] := by
  rw [wordSum, cell1_3_2, cell1_4_1]
  decide

private theorem cell1_4_3 : wordSum A B1 4 3 = !![36700160,234481700,406795620; 234481700,1134210875,1803243150; 406795620,1803243150,2875574590] := by
  rw [wordSum, cell1_3_3, cell1_4_2]
  decide

private theorem cell1_4_4 : wordSum A B1 4 4 = !![1121427600,5709252000,9246950700; 5709252000,22131680625,31450164000; 9246950700,31450164000,42602373025] := by
  rw [wordSum, cell1_3_4, cell1_4_3]
  decide

private theorem cell1_4_5 : wordSum A B1 4 5 = !![28444146000,117072982500,172035409500; 117072982500,384211903125,496978861875; 172035409500,496978861875,601918282125] := by
  rw [wordSum, cell1_3_5, cell1_4_4]
  decide

private theorem cell1_5_0 : wordSum A B1 5 0 = !![0,0,0; 0,1048576,0; 0,0,9765625] := by
  rw [wordSum]
  decide

private theorem cell1_5_1 : wordSum A B1 5 1 = !![0,4194304,0; 4194304,31457280,75787803; 0,75787803,292968750] := by
  rw [wordSum, cell1_4_1, cell1_5_0]
  decide

private theorem cell1_5_2 : wordSum A B1 5 2 = !![16777216,146800640,303151212; 146800640,1182067425,2652573105; 303151212,2652573105,6187595259] := by
  rw [wordSum, cell1_4_2, cell1_5_1]
  decide

private theorem cell1_5_3 : wordSum A B1 5 3 = !![671088640,5462272900,12126048480; 5462272900,32602633000,61890146550; 12126048480,61890146550,110785060360] := by
  rw [wordSum, cell1_4_3, cell1_5_2]
  decide

private theorem cell1_5_4 : wordSum A B1 5 4 = !![25204534800,157721896500,308190828600; 157721896500,724639586250,1193512731750; 308190828600,1193512731750,1804655067075] := by
  rw [wordSum, cell1_4_4, cell1_5_3]
  decide

private theorem cell1_5_5 : wordSum A B1 5 5 = !![756910260000,3687167827500,6315005070000; 3687167827500,13982014162500,20565953964375; 6315005070000,20565953964375,27651770583750] := by
  rw [wordSum, cell1_4_5, cell1_5_4]
  decide

theorem wordTrace1 : Matrix.trace (wordSum A B1 5 5) = 42390695006250 := by
  rw [cell1_5_5]
  decide

theorem same_word55 : Matrix.trace (wordSum (realize A) (realize B0) 5 5) =
    Matrix.trace (wordSum (realize A) (realize B1) 5 5) := by
  simp only [← map_wordSum, trace_realize, wordTrace0, wordTrace1]

end BMV55
