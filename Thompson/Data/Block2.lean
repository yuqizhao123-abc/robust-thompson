import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L12_2_active : Build ⟨0,6,2,0,0⟩ [] [2,2,2,2,2,2,2,4] := by
  intro n
  refine ⟨[], [[n+0,n+7],[n+1,n+5],[n+4,n+8],[n+10,n+12],[n+11,n+13],[n+14,n+16],[n+15,n+17],[n+2,n+9,n+3,n+6]],
    .rfl, .rfl, fresh n [0,7,1,5,4,8,10,12,11,13,14,16,15,17,2,9,3,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+9,n+8],[n+9,n+4]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+11]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+15]),([n+2,n+0,n+1],[n+2,n+8,n+5]),([n+3,n+4,n+5],[n+3,n+7,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))))
  · exact List.Perm.map (n+·) (show [6,7,9,8,10,11,12,13,14,15,16,17,2,0,1,3,4,5].Perm [0,7,1,5,4,8,10,12,11,13,14,16,15,17,2,9,3,6] by decide)
  · exact List.Perm.map (n+·) (show [6,0,9,4,10,13,12,11,14,17,16,15,2,8,5,3,7,1].Perm [0,7,1,5,4,8,10,12,11,13,14,16,15,17,2,9,3,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_j1_active : Build ⟨1,4,1,0,0⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3],[n+4,n+6],[n+5,n+7],[n+8,n+10],[n+9,n+11]],
    .rfl, .rfl, fresh n [0,2,1,3,4,6,5,7,8,10,9,11] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+5]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+9]),([n+1,n+2,n+0],[n+1,n+3,n+2])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,8,9,10,11,1,2,0].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · exact List.Perm.map (n+·) (show [0,4,7,6,5,8,11,10,9,1,3,2].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_j2_active : Build ⟨2,2,2,0,0⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3],[n+4,n+6],[n+5,n+7],[n+8,n+10],[n+9,n+11]],
    .rfl, .rfl, fresh n [0,2,1,3,4,6,5,7,8,10,9,11] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+9]),([n+1,n+2,n+0],[n+1,n+3,n+2]),([n+5,n+6,n+4],[n+5,n+7,n+6])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [3,7,8,9,10,11,1,2,0,5,6,4].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · exact List.Perm.map (n+·) (show [0,4,8,11,10,9,1,3,2,5,7,6].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_j3_active : Build ⟨3,0,3,0,0⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3],[n+4,n+6],[n+5,n+7],[n+8,n+10],[n+9,n+11]],
    .rfl, .rfl, fresh n [0,2,1,3,4,6,5,7,8,10,9,11] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+11],[n+8]),([n+1,n+2,n+0],[n+1,n+3,n+2]),([n+5,n+6,n+4],[n+5,n+7,n+6]),([n+9,n+10,n+8],[n+9,n+11,n+10])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [3,7,11,1,2,0,5,6,4,9,10,8].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · exact List.Perm.map (n+·) (show [0,4,8,1,3,2,5,7,6,9,11,10].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_b0_active : Build ⟨0,6,0,0,0⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3],[n+4,n+6],[n+5,n+7],[n+8,n+10],[n+9,n+11]],
    .rfl, .rfl, fresh n [0,2,1,3,4,6,5,7,8,10,9,11] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+1]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+5]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+9])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7,8,9,10,11].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · exact List.Perm.map (n+·) (show [0,3,2,1,4,7,6,5,8,11,10,9].Perm [0,2,1,3,4,6,5,7,8,10,9,11] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_b4_active : Build ⟨0,0,4,0,0⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+1],[n+2,n+3],[n+4,n+6],[n+5,n+7],[n+8,n+11],[n+9,n+10]],
    .rfl, .rfl, fresh n [0,1,2,3,4,6,5,7,8,11,9,10] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+4,n+8],[n+0,n+5,n+11]),([n+1,n+5,n+9],[n+1,n+4,n+10]),([n+2,n+6,n+10],[n+2,n+7,n+9]),([n+3,n+7,n+11],[n+3,n+6,n+8])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [0,4,8,1,5,9,2,6,10,3,7,11].Perm [0,1,2,3,4,6,5,7,8,11,9,10] by decide)
  · exact List.Perm.map (n+·) (show [0,5,11,1,4,10,2,7,9,3,6,8].Perm [0,1,2,3,4,6,5,7,8,11,9,10] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_2_extra_active : Build ⟨0,2,1,0,1⟩ [] [2,2,2,2,2,2] := by
  intro n
  refine ⟨[], [[n+0,n+5],[n+1,n+4],[n+2,n+6],[n+3,n+7],[n+8,n+10],[n+9,n+11]],
    .rfl, .rfl, fresh n [0,5,1,4,2,6,3,7,8,10,9,11] (by decide), ?_⟩
  intro z
  refine ⟨[([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+9]),([n+7,n+5,n+6],[n+7,n+4,n+2]),([n+0,n+1,n+2,n+3,n+4],[n+0,n+6,n+3,n+5,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [8,9,10,11,7,5,6,0,1,2,3,4].Perm [0,5,1,4,2,6,3,7,8,10,9,11] by decide)
  · exact List.Perm.map (n+·) (show [8,11,10,9,7,4,2,0,6,3,5,1].Perm [0,5,1,4,2,6,3,7,8,10,9,11] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
