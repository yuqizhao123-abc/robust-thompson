import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L12_5_active : Build ⟨0,15,2,0,0⟩ [] [5,5,5,5,5,5,2,4] := by
  intro n
  refine ⟨[], [[n+0,n+7,n+10,n+12,n+14],[n+1,n+15,n+13,n+11,n+5],[n+16,n+18,n+20,n+22,n+24],[n+17,n+25,n+23,n+21,n+19],[n+26,n+28,n+30,n+32,n+34],[n+27,n+35,n+33,n+31,n+29],[n+4,n+8],[n+2,n+9,n+3,n+6]],
    .rfl, .rfl, fresh n [0,7,10,12,14,1,15,13,11,5,16,18,20,22,24,17,25,23,21,19,26,28,30,32,34,27,35,33,31,29,4,8,2,9,3,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+9,n+8],[n+9,n+4]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+1]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+21]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+17]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+31]),([n+30,n+31],[n+30,n+33]),([n+32,n+33],[n+32,n+35]),([n+34,n+35],[n+34,n+27]),([n+2,n+0,n+1],[n+2,n+8,n+5]),([n+3,n+4,n+5],[n+3,n+7,n+11])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))))
  · exact List.Perm.map (n+·) (show [6,7,9,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,2,0,1,3,4,5].Perm [0,7,10,12,14,1,15,13,11,5,16,18,20,22,24,17,25,23,21,19,26,28,30,32,34,27,35,33,31,29,4,8,2,9,3,6] by decide)
  · exact List.Perm.map (n+·) (show [6,0,9,4,10,13,12,15,14,1,16,19,18,21,20,23,22,25,24,17,26,29,28,31,30,33,32,35,34,27,2,8,5,3,7,11].Perm [0,7,10,12,14,1,15,13,11,5,16,18,20,22,24,17,25,23,21,19,26,28,30,32,34,27,35,33,31,29,4,8,2,9,3,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j1_active : Build ⟨1,13,1,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+7,n+5],[n+1,n+3,n+4,n+6,n+8],[n+10,n+12,n+14,n+16,n+18],[n+11,n+19,n+17,n+15,n+13],[n+20,n+22,n+24,n+26,n+28],[n+21,n+29,n+27,n+25,n+23]],
    .rfl, .rfl, fresh n [0,2,9,7,5,1,3,4,6,8,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+11]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+21]),([n+1,n+2,n+0],[n+1,n+3,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,1,2,0].Perm [0,2,9,7,5,1,3,4,6,8,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · exact List.Perm.map (n+·) (show [0,4,7,6,9,8,2,10,13,12,15,14,17,16,19,18,11,20,23,22,25,24,27,26,29,28,21,1,3,5].Perm [0,2,9,7,5,1,3,4,6,8,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j2_active : Build ⟨2,11,2,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+7,n+5],[n+1,n+3,n+4,n+6,n+8],[n+10,n+12,n+19,n+17,n+15],[n+11,n+13,n+14,n+16,n+18],[n+20,n+22,n+24,n+26,n+28],[n+21,n+29,n+27,n+25,n+23]],
    .rfl, .rfl, fresh n [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,24,26,28,21,29,27,25,23] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+13],[n+10]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+12]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+21]),([n+1,n+2,n+0],[n+1,n+3,n+5]),([n+11,n+12,n+10],[n+11,n+13,n+15])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,13,4,5,6,7,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,1,2,0,11,12,10].Perm [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,24,26,28,21,29,27,25,23] by decide)
  · exact List.Perm.map (n+·) (show [0,10,4,7,6,9,8,2,14,17,16,19,18,12,20,23,22,25,24,27,26,29,28,21,1,3,5,11,13,15].Perm [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,24,26,28,21,29,27,25,23] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j3_active : Build ⟨3,9,3,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+7,n+5],[n+1,n+3,n+4,n+6,n+8],[n+10,n+12,n+19,n+17,n+15],[n+11,n+13,n+14,n+16,n+18],[n+20,n+22,n+29,n+27,n+25],[n+21,n+23,n+24,n+26,n+28]],
    .rfl, .rfl, fresh n [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+13],[n+10]),([n+23],[n+20]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+12]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+22]),([n+1,n+2,n+0],[n+1,n+3,n+5]),([n+11,n+12,n+10],[n+11,n+13,n+15]),([n+21,n+22,n+20],[n+21,n+23,n+25])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,13,23,4,5,6,7,8,9,14,15,16,17,18,19,24,25,26,27,28,29,1,2,0,11,12,10,21,22,20].Perm [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · exact List.Perm.map (n+·) (show [0,10,20,4,7,6,9,8,2,14,17,16,19,18,12,24,27,26,29,28,22,1,3,5,11,13,15,21,23,25].Perm [0,2,9,7,5,1,3,4,6,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j4_active : Build ⟨4,7,4,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+4,n+6],[n+1,n+3,n+5,n+7,n+8],[n+10,n+12,n+19,n+17,n+15],[n+11,n+13,n+14,n+16,n+18],[n+20,n+22,n+29,n+27,n+25],[n+21,n+23,n+24,n+26,n+28]],
    .rfl, .rfl, fresh n [0,2,9,4,6,1,3,5,7,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+13],[n+10]),([n+23],[n+20]),([n+8,n+9],[n+8,n+2]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+12]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+22]),([n+1,n+2,n+0],[n+1,n+3,n+6]),([n+5,n+6,n+4],[n+5,n+7,n+9]),([n+11,n+12,n+10],[n+11,n+13,n+15]),([n+21,n+22,n+20],[n+21,n+23,n+25])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,7,13,23,8,9,14,15,16,17,18,19,24,25,26,27,28,29,1,2,0,5,6,4,11,12,10,21,22,20].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · exact List.Perm.map (n+·) (show [0,4,10,20,8,2,14,17,16,19,18,12,24,27,26,29,28,22,1,3,6,5,7,9,11,13,15,21,23,25].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,17,15,11,13,14,16,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j5_active : Build ⟨5,5,5,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+4,n+6],[n+1,n+3,n+5,n+7,n+8],[n+10,n+12,n+19,n+14,n+16],[n+11,n+13,n+15,n+17,n+18],[n+20,n+22,n+29,n+27,n+25],[n+21,n+23,n+24,n+26,n+28]],
    .rfl, .rfl, fresh n [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,27,25,21,23,24,26,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+13],[n+10]),([n+17],[n+14]),([n+23],[n+20]),([n+8,n+9],[n+8,n+2]),([n+18,n+19],[n+18,n+12]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+22]),([n+1,n+2,n+0],[n+1,n+3,n+6]),([n+5,n+6,n+4],[n+5,n+7,n+9]),([n+11,n+12,n+10],[n+11,n+13,n+16]),([n+15,n+16,n+14],[n+15,n+17,n+19]),([n+21,n+22,n+20],[n+21,n+23,n+25])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,7,13,17,23,8,9,18,19,24,25,26,27,28,29,1,2,0,5,6,4,11,12,10,15,16,14,21,22,20].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · exact List.Perm.map (n+·) (show [0,4,10,14,20,8,2,18,12,24,27,26,29,28,22,1,3,6,5,7,9,11,13,16,15,17,19,21,23,25].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,27,25,21,23,24,26,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j6_active : Build ⟨6,3,6,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+9,n+4,n+6],[n+1,n+3,n+5,n+7,n+8],[n+10,n+12,n+19,n+14,n+16],[n+11,n+13,n+15,n+17,n+18],[n+20,n+22,n+29,n+24,n+26],[n+21,n+23,n+25,n+27,n+28]],
    .rfl, .rfl, fresh n [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+13],[n+10]),([n+17],[n+14]),([n+23],[n+20]),([n+27],[n+24]),([n+8,n+9],[n+8,n+2]),([n+18,n+19],[n+18,n+12]),([n+28,n+29],[n+28,n+22]),([n+1,n+2,n+0],[n+1,n+3,n+6]),([n+5,n+6,n+4],[n+5,n+7,n+9]),([n+11,n+12,n+10],[n+11,n+13,n+16]),([n+15,n+16,n+14],[n+15,n+17,n+19]),([n+21,n+22,n+20],[n+21,n+23,n+26]),([n+25,n+26,n+24],[n+25,n+27,n+29])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [3,7,13,17,23,27,8,9,18,19,28,29,1,2,0,5,6,4,11,12,10,15,16,14,21,22,20,25,26,24].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · exact List.Perm.map (n+·) (show [0,4,10,14,20,24,8,2,18,12,28,22,1,3,6,5,7,9,11,13,16,15,17,19,21,23,26,25,27,29].Perm [0,2,9,4,6,1,3,5,7,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j7_active : Build ⟨7,4,5,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+1,n+3,n+2,n+4],[n+5,n+9,n+7,n+6,n+8],[n+10,n+12,n+19,n+14,n+16],[n+11,n+13,n+15,n+17,n+18],[n+20,n+22,n+29,n+24,n+26],[n+21,n+23,n+25,n+27,n+28]],
    .rfl, .rfl, fresh n [0,1,3,2,4,5,9,7,6,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0],[n+1]),([n+4],[n+3]),([n+5],[n+7]),([n+13],[n+10]),([n+17],[n+14]),([n+23],[n+20]),([n+27],[n+24]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+5]),([n+18,n+19],[n+18,n+12]),([n+28,n+29],[n+28,n+22]),([n+2,n+3,n+1],[n+2,n+4,n+0]),([n+11,n+12,n+10],[n+11,n+13,n+16]),([n+15,n+16,n+14],[n+15,n+17,n+19]),([n+21,n+22,n+20],[n+21,n+23,n+26]),([n+25,n+26,n+24],[n+25,n+27,n+29])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))))))))))))
  · exact List.Perm.map (n+·) (show [0,4,5,13,17,23,27,6,7,8,9,18,19,28,29,2,3,1,11,12,10,15,16,14,21,22,20,25,26,24].Perm [0,1,3,2,4,5,9,7,6,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · exact List.Perm.map (n+·) (show [1,3,7,10,14,20,24,6,9,8,5,18,12,28,22,2,4,0,11,13,16,15,17,19,21,23,26,25,27,29].Perm [0,1,3,2,4,5,9,7,6,8,10,12,19,14,16,11,13,15,17,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_j8_active : Build ⟨8,5,4,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+1,n+3,n+2,n+4],[n+5,n+9,n+7,n+6,n+8],[n+10,n+11,n+13,n+12,n+14],[n+15,n+19,n+17,n+16,n+18],[n+20,n+22,n+29,n+24,n+26],[n+21,n+23,n+25,n+27,n+28]],
    .rfl, .rfl, fresh n [0,1,3,2,4,5,9,7,6,8,10,11,13,12,14,15,19,17,16,18,20,22,29,24,26,21,23,25,27,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0],[n+1]),([n+4],[n+3]),([n+5],[n+7]),([n+10],[n+11]),([n+14],[n+13]),([n+15],[n+17]),([n+23],[n+20]),([n+27],[n+24]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+5]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+15]),([n+28,n+29],[n+28,n+22]),([n+2,n+3,n+1],[n+2,n+4,n+0]),([n+12,n+13,n+11],[n+12,n+14,n+10]),([n+21,n+22,n+20],[n+21,n+23,n+26]),([n+25,n+26,n+24],[n+25,n+27,n+29])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))))
  · exact List.Perm.map (n+·) (show [0,4,5,10,14,15,23,27,6,7,8,9,16,17,18,19,28,29,2,3,1,12,13,11,21,22,20,25,26,24].Perm [0,1,3,2,4,5,9,7,6,8,10,11,13,12,14,15,19,17,16,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · exact List.Perm.map (n+·) (show [1,3,7,11,13,17,20,24,6,9,8,5,16,19,18,15,28,22,2,4,0,12,14,10,21,23,26,25,27,29].Perm [0,1,3,2,4,5,9,7,6,8,10,11,13,12,14,15,19,17,16,18,20,22,29,24,26,21,23,25,27,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_b0_active : Build ⟨0,15,0,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+4,n+6,n+8],[n+1,n+9,n+7,n+5,n+3],[n+10,n+12,n+14,n+16,n+18],[n+11,n+19,n+17,n+15,n+13],[n+20,n+22,n+24,n+26,n+28],[n+21,n+29,n+27,n+25,n+23]],
    .rfl, .rfl, fresh n [0,2,4,6,8,1,9,7,5,3,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+5]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+1]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+11]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+21])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29].Perm [0,2,4,6,8,1,9,7,5,3,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · exact List.Perm.map (n+·) (show [0,3,2,5,4,7,6,9,8,1,10,13,12,15,14,17,16,19,18,11,20,23,22,25,24,27,26,29,28,21].Perm [0,2,4,6,8,1,9,7,5,3,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_b2_active : Build ⟨0,12,2,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+6,n+8,n+1,n+5],[n+2,n+9,n+7,n+3,n+4],[n+10,n+12,n+14,n+16,n+18],[n+11,n+19,n+17,n+15,n+13],[n+20,n+22,n+24,n+26,n+28],[n+21,n+29,n+27,n+25,n+23]],
    .rfl, .rfl, fresh n [0,6,8,1,5,2,9,7,3,4,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+11]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+21]),([n+0,n+1,n+2],[n+0,n+7,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))))))))))
  · exact List.Perm.map (n+·) (show [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5].Perm [0,6,8,1,5,2,9,7,3,4,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · exact List.Perm.map (n+·) (show [6,9,8,2,10,13,12,15,14,17,16,19,18,11,20,23,22,25,24,27,26,29,28,21,0,7,4,3,5,1].Perm [0,6,8,1,5,2,9,7,3,4,10,12,14,16,18,11,19,17,15,13,20,22,24,26,28,21,29,27,25,23] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_b4_active : Build ⟨0,9,4,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+6,n+8,n+1,n+5],[n+2,n+9,n+7,n+3,n+4],[n+10,n+16,n+18,n+11,n+15],[n+12,n+19,n+17,n+13,n+14],[n+20,n+22,n+24,n+26,n+28],[n+21,n+29,n+27,n+25,n+23]],
    .rfl, .rfl, fresh n [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,22,24,26,28,21,29,27,25,23] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+12]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+25]),([n+24,n+25],[n+24,n+27]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+21]),([n+0,n+1,n+2],[n+0,n+7,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1]),([n+10,n+11,n+12],[n+10,n+17,n+14]),([n+13,n+14,n+15],[n+13,n+15,n+11])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))))
  · exact List.Perm.map (n+·) (show [6,7,8,9,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,10,11,12,13,14,15].Perm [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,22,24,26,28,21,29,27,25,23] by decide)
  · exact List.Perm.map (n+·) (show [6,9,8,2,16,19,18,12,20,23,22,25,24,27,26,29,28,21,0,7,4,3,5,1,10,17,14,13,15,11].Perm [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,22,24,26,28,21,29,27,25,23] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_b6_active : Build ⟨0,6,6,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+6,n+8,n+1,n+5],[n+2,n+9,n+7,n+3,n+4],[n+10,n+16,n+18,n+11,n+15],[n+12,n+19,n+17,n+13,n+14],[n+20,n+26,n+28,n+21,n+25],[n+22,n+29,n+27,n+23,n+24]],
    .rfl, .rfl, fresh n [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,26,28,21,25,22,29,27,23,24] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+2]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+12]),([n+26,n+27],[n+26,n+29]),([n+28,n+29],[n+28,n+22]),([n+0,n+1,n+2],[n+0,n+7,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1]),([n+10,n+11,n+12],[n+10,n+17,n+14]),([n+13,n+14,n+15],[n+13,n+15,n+11]),([n+20,n+21,n+22],[n+20,n+27,n+24]),([n+23,n+24,n+25],[n+23,n+25,n+21])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))))))))
  · exact List.Perm.map (n+·) (show [6,7,8,9,16,17,18,19,26,27,28,29,0,1,2,3,4,5,10,11,12,13,14,15,20,21,22,23,24,25].Perm [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,26,28,21,25,22,29,27,23,24] by decide)
  · exact List.Perm.map (n+·) (show [6,9,8,2,16,19,18,12,26,29,28,22,0,7,4,3,5,1,10,17,14,13,15,11,20,27,24,23,25,21].Perm [0,6,8,1,5,2,9,7,3,4,10,16,18,11,15,12,19,17,13,14,20,26,28,21,25,22,29,27,23,24] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_5_b8_active : Build ⟨0,3,8,0,0⟩ [] [5,5,5,5,5,5] := by
  intro n
  refine ⟨[], [[n+0,n+1,n+2,n+3,n+4],[n+5,n+6,n+7,n+8,n+9],[n+10,n+13,n+11,n+14,n+12],[n+15,n+16,n+19,n+17,n+18],[n+20,n+21,n+24,n+22,n+23],[n+25,n+26,n+29,n+27,n+28]],
    .rfl, .rfl, fresh n [0,1,2,3,4,5,6,7,8,9,10,13,11,14,12,15,16,19,17,18,20,21,24,22,23,25,26,29,27,28] (by decide), ?_⟩
  intro z
  refine ⟨[([n+18,n+19],[n+18,n+16]),([n+23,n+24],[n+23,n+21]),([n+28,n+29],[n+28,n+26]),([n+0,n+5,n+10],[n+0,n+6,n+12]),([n+1,n+6,n+11],[n+1,n+7,n+13]),([n+2,n+7,n+12],[n+2,n+8,n+14]),([n+3,n+8,n+13],[n+3,n+9,n+10]),([n+4,n+9,n+14],[n+4,n+5,n+11]),([n+15,n+16,n+17],[n+15,n+17,n+19]),([n+20,n+21,n+22],[n+20,n+22,n+24]),([n+25,n+26,n+27],[n+25,n+27,n+29])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))))
  · exact List.Perm.map (n+·) (show [18,19,23,24,28,29,0,5,10,1,6,11,2,7,12,3,8,13,4,9,14,15,16,17,20,21,22,25,26,27].Perm [0,1,2,3,4,5,6,7,8,9,10,13,11,14,12,15,16,19,17,18,20,21,24,22,23,25,26,29,27,28] by decide)
  · exact List.Perm.map (n+·) (show [18,16,23,21,28,26,0,6,12,1,7,13,2,8,14,3,9,10,4,5,11,15,17,19,20,22,24,25,27,29].Perm [0,1,2,3,4,5,6,7,8,9,10,13,11,14,12,15,16,19,17,18,20,21,24,22,23,25,26,29,27,28] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
