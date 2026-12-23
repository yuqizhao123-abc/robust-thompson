import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L12_3_active : Build ⟨0,3,2,0,0⟩ [] [3,3,2,4] := by
  intro n
  refine ⟨[], [[n+0,n+7,n+10],[n+1,n+11,n+5],[n+4,n+8],[n+2,n+9,n+3,n+6]],
    .rfl, .rfl, fresh n [0,7,10,1,11,5,4,8,2,9,3,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+9,n+8],[n+9,n+4]),([n+10,n+11],[n+10,n+1]),([n+2,n+0,n+1],[n+2,n+8,n+5]),([n+3,n+4,n+5],[n+3,n+7,n+11])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))
  · exact List.Perm.map (n+·) (show [6,7,9,8,10,11,2,0,1,3,4,5].Perm [0,7,10,1,11,5,4,8,2,9,3,6] by decide)
  · exact List.Perm.map (n+·) (show [6,0,9,4,10,1,2,8,5,3,7,11].Perm [0,7,10,1,11,5,4,8,2,9,3,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_3_j1_active : Build ⟨1,1,1,0,0⟩ [] [3,3] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+5],[n+1,n+3,n+4]],
    .rfl, .rfl, fresh n [0,2,5,1,3,4] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+4,n+5],[n+4,n+2]),([n+1,n+2,n+0],[n+1,n+3,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [3,4,5,1,2,0].Perm [0,2,5,1,3,4] by decide)
  · exact List.Perm.map (n+·) (show [0,4,2,1,3,5].Perm [0,2,5,1,3,4] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_3_j2_active : Build ⟨2,2,0,0,0⟩ [] [3,3] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+1],[n+3,n+5,n+4]],
    .rfl, .rfl, fresh n [0,2,1,3,5,4] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0],[n+2]),([n+3],[n+5]),([n+1,n+2],[n+1,n+0]),([n+4,n+5],[n+4,n+3])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [0,3,1,2,4,5].Perm [0,2,1,3,5,4] by decide)
  · exact List.Perm.map (n+·) (show [2,5,1,0,4,3].Perm [0,2,1,3,5,4] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_3_b0_active : Build ⟨0,3,0,0,0⟩ [] [3,3] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+4],[n+1,n+5,n+3]],
    .rfl, .rfl, fresh n [0,2,4,1,5,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+5]),([n+4,n+5],[n+4,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5].Perm [0,2,4,1,5,3] by decide)
  · exact List.Perm.map (n+·) (show [0,3,2,5,4,1].Perm [0,2,4,1,5,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_3_b2_active : Build ⟨0,0,2,0,0⟩ [] [3,3] := by
  intro n
  refine ⟨[], [[n+0,n+1,n+5],[n+2,n+3,n+4]],
    .rfl, .rfl, fresh n [0,1,5,2,3,4] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1,n+2],[n+0,n+2,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5].Perm [0,1,5,2,3,4] by decide)
  · exact List.Perm.map (n+·) (show [0,2,4,3,5,1].Perm [0,1,5,2,3,4] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
