import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L10_1_closed : Build ⟨0,1,0,0,0⟩ [] [1,1] := by
  intro n
  refine ⟨[], [[n+0],[n+1]],
    .rfl, .rfl, fresh n [0,1] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))
  · exact List.Perm.map (n+·) (show [0,1].Perm [0,1] by decide)
  · exact List.Perm.map (n+·) (show [0,1].Perm [0,1] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L10_1_link : Link ⟨0,1,0,0,0⟩ 2 [] := by
  intro n
  refine ⟨⟨n+1,[],[n+0]⟩, [],
    rfl, .rfl, fresh n [1,0] (by decide), ?_⟩
  intro y
  refine ⟨[([n+0,n+1],[n+0,y])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))
  · exact List.Perm.map (n+·) (show [0,1].Perm [1,0] by decide)
  · exact List.Perm.map (fun i => if i = 1 then y else n+i) (show [0,1].Perm [1,0] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L10_2_closed : Build ⟨1,0,1,0,0⟩ [] [2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3]],
    .rfl, .rfl, fresh n [0,2,1,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+1,n+2,n+0],[n+1,n+3,n+2])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))
  · exact List.Perm.map (n+·) (show [3,1,2,0].Perm [0,2,1,3] by decide)
  · exact List.Perm.map (n+·) (show [0,1,3,2].Perm [0,2,1,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L10_3_closed : Build ⟨0,0,2,0,0⟩ [] [3,3] := by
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

theorem L10_4_closed : Build ⟨0,0,0,2,0⟩ [] [4,4] := by
  intro n
  refine ⟨[], [[n+0,n+1,n+7,n+2],[n+3,n+5,n+6,n+4]],
    .rfl, .rfl, fresh n [0,1,7,2,3,5,6,4] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1,n+2,n+3],[n+0,n+2,n+1,n+4]),([n+5,n+6,n+7,n+4],[n+5,n+7,n+3,n+6])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))
  · exact List.Perm.map (n+·) (show [0,1,2,3,5,6,7,4].Perm [0,1,7,2,3,5,6,4] by decide)
  · exact List.Perm.map (n+·) (show [0,2,1,4,5,7,3,6].Perm [0,1,7,2,3,5,6,4] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L11_3_active : Build ⟨0,0,1,0,0⟩ [3] [] := by
  intro n
  refine ⟨[⟨n+1,[n+2],[n+0]⟩], [],
    .rfl, .rfl, fresh n [1,2,0] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1,n+2],[n+0,n+2,z (n+1)])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))
  · exact List.Perm.map (n+·) (show [0,1,2].Perm [1,2,0] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else n+i) (show [0,2,1].Perm [1,2,0] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L11_2_2_active : Build ⟨0,2,0,0,0⟩ [] [2,2] := by
  intro n
  refine ⟨[], [[n+0,n+2],[n+1,n+3]],
    .rfl, .rfl, fresh n [0,2,1,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))
  · exact List.Perm.map (n+·) (show [0,1,2,3].Perm [0,2,1,3] by decide)
  · exact List.Perm.map (n+·) (show [0,3,2,1].Perm [0,2,1,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L11_2_4_active : Build ⟨0,1,0,1,0⟩ [] [2,4] := by
  intro n
  refine ⟨[], [[n+0,n+5],[n+1,n+2,n+4,n+3]],
    .rfl, .rfl, fresh n [0,5,1,2,4,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+4,n+5],[n+4,n+0]),([n+1,n+2,n+3,n+0],[n+1,n+3,n+2,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))
  · exact List.Perm.map (n+·) (show [4,5,1,2,3,0].Perm [0,5,1,2,4,3] by decide)
  · exact List.Perm.map (n+·) (show [4,0,1,3,2,5].Perm [0,5,1,2,4,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L11_2_6_active : Build ⟨0,1,2,0,0⟩ [6] [2] := by
  intro n
  refine ⟨[⟨n+3,[n+4,n+1],[n+5,n+0,n+7]⟩], [[n+2,n+6]],
    .rfl, .rfl, fresh n [3,4,1,5,0,7,2,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+1,n+2,n+0],[n+1,z (n+3),n+5]),([n+4,n+5,n+3],[n+4,n+2,n+7])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [6,7,1,2,0,4,5,3].Perm [3,4,1,5,0,7,2,6] by decide)
  · exact List.Perm.map (fun i => if i = 3 then z (n+3) else n+i) (show [6,0,1,3,5,4,2,7].Perm [3,4,1,5,0,7,2,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L11_4_4_active : Build ⟨0,1,2,0,0⟩ [4,4] [] := by
  intro n
  refine ⟨[⟨n+1,[n+5],[n+0,n+6]⟩,⟨n+4,[n+2,n+7],[n+3]⟩], [],
    .rfl, .rfl, fresh n [1,4,5,0,6,2,7,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+2]),([n+0,n+1,n+2],[n+0,n+7,z (n+4)]),([n+3,n+4,n+5],[n+3,n+5,z (n+1)])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [6,7,0,1,2,3,4,5].Perm [1,4,5,0,6,2,7,3] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else if i = 4 then z (n+4) else n+i) (show [6,2,0,7,4,3,5,1].Perm [1,4,5,0,6,2,7,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
