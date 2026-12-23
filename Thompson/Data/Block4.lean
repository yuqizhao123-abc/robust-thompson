import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L12_4_active : Build ⟨0,4,2,0,0⟩ [] [4,4,2,4] := by
  intro n
  refine ⟨[], [[n+0,n+7,n+10,n+12],[n+1,n+13,n+11,n+5],[n+4,n+8],[n+2,n+9,n+3,n+6]],
    .rfl, .rfl, fresh n [0,7,10,12,1,13,11,5,4,8,2,9,3,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+9,n+8],[n+9,n+4]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+1]),([n+2,n+0,n+1],[n+2,n+8,n+5]),([n+3,n+4,n+5],[n+3,n+7,n+11])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [6,7,9,8,10,11,12,13,2,0,1,3,4,5].Perm [0,7,10,12,1,13,11,5,4,8,2,9,3,6] by decide)
  · exact List.Perm.map (n+·) (show [6,0,9,4,10,13,12,1,2,8,5,3,7,11].Perm [0,7,10,12,1,13,11,5,4,8,2,9,3,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L12_4_link : Link ⟨0,4,2,0,0⟩ 8 [2,4] := by
  intro n
  refine ⟨⟨n+1,[n+13,n+11,n+5],[n+0,n+7,n+10,n+12]⟩, [[n+4,n+8],[n+2,n+9,n+3,n+6]],
    rfl, .rfl, fresh n [1,13,11,5,0,7,10,12,4,8,2,9,3,6] (by decide), ?_⟩
  intro y
  refine ⟨[([n+6,n+7],[n+6,n+0]),([n+9,n+8],[n+9,n+4]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,y]),([n+2,n+0,n+1],[n+2,n+8,n+5]),([n+3,n+4,n+5],[n+3,n+7,n+11])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [6,7,9,8,10,11,12,13,2,0,1,3,4,5].Perm [1,13,11,5,0,7,10,12,4,8,2,9,3,6] by decide)
  · exact List.Perm.map (fun i => if i = 1 then y else n+i) (show [6,0,9,4,10,13,12,1,2,8,5,3,7,11].Perm [1,13,11,5,0,7,10,12,4,8,2,9,3,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j1_active : Build ⟨1,2,1,0,0⟩ [] [4,4] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+7,n+5],[n+1,n+3,n+4,n+6]],
    .rfl, .rfl, fresh n [0,2,7,5,1,3,4,6] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+2]),([n+1,n+2,n+0],[n+1,n+3,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,1,2,0].Perm [0,2,7,5,1,3,4,6] by decide)
  · exact List.Perm.map (n+·) (show [0,4,7,6,2,1,3,5].Perm [0,2,7,5,1,3,4,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j1_link : Link ⟨1,2,1,0,0⟩ 8 [] := by
  intro n
  refine ⟨⟨n+2,[n+7,n+5,n+0],[n+1,n+3,n+4,n+6]⟩, [],
    rfl, .rfl, fresh n [2,7,5,0,1,3,4,6] (by decide), ?_⟩
  intro y
  refine ⟨[([n+3],[n+0]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,y]),([n+1,n+2,n+0],[n+1,n+3,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,1,2,0].Perm [2,7,5,0,1,3,4,6] by decide)
  · exact List.Perm.map (fun i => if i = 2 then y else n+i) (show [0,4,7,6,2,1,3,5].Perm [2,7,5,0,1,3,4,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j1_fixed : Build ⟨1,2,1,0,0⟩ [] [1,1,1,1,1,1,1,1] := by
  intro n
  refine ⟨[], [[n+0],[n+1],[n+2],[n+3],[n+4],[n+5],[n+6],[n+7]],
    .rfl, .rfl, fresh n [0,1,2,3,4,5,6,7] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+3]),([n+4,n+5],[n+4,n+5]),([n+6,n+7],[n+6,n+7]),([n+1,n+2,n+0],[n+1,n+2,n+0])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,1,2,0].Perm [0,1,2,3,4,5,6,7] by decide)
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,1,2,0].Perm [0,1,2,3,4,5,6,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j2_active : Build ⟨2,0,2,0,0⟩ [] [4,4] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+4,n+6],[n+1,n+3,n+5,n+7]],
    .rfl, .rfl, fresh n [0,2,4,6,1,3,5,7] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+1,n+2,n+0],[n+1,n+3,n+6]),([n+5,n+6,n+4],[n+5,n+7,n+2])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,7,1,2,0,5,6,4].Perm [0,2,4,6,1,3,5,7] by decide)
  · exact List.Perm.map (n+·) (show [0,4,1,3,6,5,7,2].Perm [0,2,4,6,1,3,5,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j2_link : Link ⟨2,0,2,0,0⟩ 8 [] := by
  intro n
  refine ⟨⟨n+2,[n+4,n+6,n+0],[n+1,n+3,n+5,n+7]⟩, [],
    rfl, .rfl, fresh n [2,4,6,0,1,3,5,7] (by decide), ?_⟩
  intro y
  refine ⟨[([n+3],[n+0]),([n+7],[n+4]),([n+1,n+2,n+0],[n+1,n+3,n+6]),([n+5,n+6,n+4],[n+5,n+7,y])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,7,1,2,0,5,6,4].Perm [2,4,6,0,1,3,5,7] by decide)
  · exact List.Perm.map (fun i => if i = 2 then y else n+i) (show [0,4,1,3,6,5,7,2].Perm [2,4,6,0,1,3,5,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_j2_fixed : Build ⟨2,0,2,0,0⟩ [] [1,1,1,1,1,1,1,1] := by
  intro n
  refine ⟨[], [[n+0],[n+1],[n+2],[n+3],[n+4],[n+5],[n+6],[n+7]],
    .rfl, .rfl, fresh n [0,1,2,3,4,5,6,7] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[n+3]),([n+7],[n+7]),([n+1,n+2,n+0],[n+1,n+2,n+0]),([n+5,n+6,n+4],[n+5,n+6,n+4])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [3,7,1,2,0,5,6,4].Perm [0,1,2,3,4,5,6,7] by decide)
  · exact List.Perm.map (n+·) (show [3,7,1,2,0,5,6,4].Perm [0,1,2,3,4,5,6,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b0_active : Build ⟨0,4,0,0,0⟩ [] [4,4] := by
  intro n
  refine ⟨[], [[n+0,n+2,n+4,n+6],[n+1,n+7,n+5,n+3]],
    .rfl, .rfl, fresh n [0,2,4,6,1,7,5,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+5]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7].Perm [0,2,4,6,1,7,5,3] by decide)
  · exact List.Perm.map (n+·) (show [0,3,2,5,4,7,6,1].Perm [0,2,4,6,1,7,5,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b0_link : Link ⟨0,4,0,0,0⟩ 8 [] := by
  intro n
  refine ⟨⟨n+1,[n+7,n+5,n+3],[n+0,n+2,n+4,n+6]⟩, [],
    rfl, .rfl, fresh n [1,7,5,3,0,2,4,6] (by decide), ?_⟩
  intro y
  refine ⟨[([n+0,n+1],[n+0,n+3]),([n+2,n+3],[n+2,n+5]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,y])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7].Perm [1,7,5,3,0,2,4,6] by decide)
  · exact List.Perm.map (fun i => if i = 1 then y else n+i) (show [0,3,2,5,4,7,6,1].Perm [1,7,5,3,0,2,4,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b0_fixed : Build ⟨0,4,0,0,0⟩ [] [1,1,1,1,1,1,1,1] := by
  intro n
  refine ⟨[], [[n+0],[n+1],[n+2],[n+3],[n+4],[n+5],[n+6],[n+7]],
    .rfl, .rfl, fresh n [0,1,2,3,4,5,6,7] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1],[n+0,n+1]),([n+2,n+3],[n+2,n+3]),([n+4,n+5],[n+4,n+5]),([n+6,n+7],[n+6,n+7])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7].Perm [0,1,2,3,4,5,6,7] by decide)
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7].Perm [0,1,2,3,4,5,6,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b2_active : Build ⟨0,1,2,0,0⟩ [] [4,4] := by
  intro n
  refine ⟨[], [[n+0,n+6,n+1,n+5],[n+2,n+7,n+3,n+4]],
    .rfl, .rfl, fresh n [0,6,1,5,2,7,3,4] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+2]),([n+0,n+1,n+2],[n+0,n+7,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [6,7,0,1,2,3,4,5].Perm [0,6,1,5,2,7,3,4] by decide)
  · exact List.Perm.map (n+·) (show [6,2,0,7,4,3,5,1].Perm [0,6,1,5,2,7,3,4] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b2_link : Link ⟨0,1,2,0,0⟩ 8 [] := by
  intro n
  refine ⟨⟨n+2,[n+7,n+3,n+4],[n+1,n+5,n+0,n+6]⟩, [],
    rfl, .rfl, fresh n [2,7,3,4,1,5,0,6] (by decide), ?_⟩
  intro y
  refine ⟨[([n+6,n+7],[n+6,y]),([n+0,n+1,n+2],[n+0,n+7,n+4]),([n+3,n+4,n+5],[n+3,n+5,n+1])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [6,7,0,1,2,3,4,5].Perm [2,7,3,4,1,5,0,6] by decide)
  · exact List.Perm.map (fun i => if i = 2 then y else n+i) (show [6,2,0,7,4,3,5,1].Perm [2,7,3,4,1,5,0,6] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.link, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_4_b2_fixed : Build ⟨0,1,2,0,0⟩ [] [1,1,1,1,1,1,1,1] := by
  intro n
  refine ⟨[], [[n+0],[n+1],[n+2],[n+3],[n+4],[n+5],[n+6],[n+7]],
    .rfl, .rfl, fresh n [0,1,2,3,4,5,6,7] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+7]),([n+0,n+1,n+2],[n+0,n+1,n+2]),([n+3,n+4,n+5],[n+3,n+4,n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))
  · exact List.Perm.map (n+·) (show [6,7,0,1,2,3,4,5].Perm [0,1,2,3,4,5,6,7] by decide)
  · exact List.Perm.map (n+·) (show [6,7,0,1,2,3,4,5].Perm [0,1,2,3,4,5,6,7] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
