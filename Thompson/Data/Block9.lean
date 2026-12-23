import Thompson.Seeds

/- Generated from certs/witnesses.json by scripts/emit.py. -/
namespace Thompson.Seeds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem L12_9_active : Build ⟨0,6,4,0,0⟩ [9,9] [2,4] := by
  intro n
  refine ⟨[⟨n+1,[n+5],[n+0,n+6,n+13,n+16,n+18,n+20,n+22]⟩,⟨n+4,[n+2,n+23,n+21,n+19,n+17,n+11,n+7],[n+3]⟩], [[n+10,n+14],[n+8,n+15,n+9,n+12]],
    .rfl, .rfl, fresh n [1,4,5,0,6,13,16,18,20,22,2,23,21,19,17,11,7,3,10,14,8,15,9,12] (by decide), ?_⟩
  intro z
  refine ⟨[([n+12,n+13],[n+12,n+6]),([n+15,n+14],[n+15,n+10]),([n+16,n+17],[n+16,n+19]),([n+18,n+19],[n+18,n+21]),([n+20,n+21],[n+20,n+23]),([n+22,n+23],[n+22,n+2]),([n+0,n+1,n+2],[n+0,n+7,z (n+4)]),([n+3,n+4,n+5],[n+3,n+5,z (n+1)]),([n+8,n+6,n+7],[n+8,n+14,n+11]),([n+9,n+10,n+11],[n+9,n+13,n+17])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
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
      (by simp [Marked])))))))))))
  · exact List.Perm.map (n+·) (show [12,13,15,14,16,17,18,19,20,21,22,23,0,1,2,3,4,5,8,6,7,9,10,11].Perm [1,4,5,0,6,13,16,18,20,22,2,23,21,19,17,11,7,3,10,14,8,15,9,12] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else if i = 4 then z (n+4) else n+i) (show [12,6,15,10,16,19,18,21,20,23,22,2,0,7,4,3,5,1,8,14,11,9,13,17].Perm [1,4,5,0,6,13,16,18,20,22,2,23,21,19,17,11,7,3,10,14,8,15,9,12] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_j1_active : Build ⟨1,7,1,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+0,[],[n+2,n+17,n+15,n+13,n+11,n+9,n+7,n+5]⟩,⟨n+3,[n+4,n+6,n+8,n+10,n+12,n+14,n+16,n+1],[]⟩], [],
    .rfl, .rfl, fresh n [0,3,2,17,15,13,11,9,7,5,4,6,8,10,12,14,16,1] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[z (n+0)]),([n+4,n+5],[n+4,n+7]),([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+2]),([n+1,n+2,n+0],[n+1,z (n+3),n+5])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))
  · exact List.Perm.map (n+·) (show [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,1,2,0].Perm [0,3,2,17,15,13,11,9,7,5,4,6,8,10,12,14,16,1] by decide)
  · exact List.Perm.map (fun i => if i = 0 then z (n+0) else if i = 3 then z (n+3) else n+i) (show [0,4,7,6,9,8,11,10,13,12,15,14,17,16,2,1,3,5].Perm [0,3,2,17,15,13,11,9,7,5,4,6,8,10,12,14,16,1] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_j2_active : Build ⟨2,5,2,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+0,[],[n+2,n+17,n+15,n+13,n+11,n+9,n+4,n+6]⟩,⟨n+3,[n+5,n+7,n+8,n+10,n+12,n+14,n+16,n+1],[]⟩], [],
    .rfl, .rfl, fresh n [0,3,2,17,15,13,11,9,4,6,5,7,8,10,12,14,16,1] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[z (n+0)]),([n+7],[n+4]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+2]),([n+1,n+2,n+0],[n+1,z (n+3),n+6]),([n+5,n+6,n+4],[n+5,n+7,n+9])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))
  · exact List.Perm.map (n+·) (show [3,7,8,9,10,11,12,13,14,15,16,17,1,2,0,5,6,4].Perm [0,3,2,17,15,13,11,9,4,6,5,7,8,10,12,14,16,1] by decide)
  · exact List.Perm.map (fun i => if i = 0 then z (n+0) else if i = 3 then z (n+3) else n+i) (show [0,4,8,11,10,13,12,15,14,17,16,2,1,3,6,5,7,9].Perm [0,3,2,17,15,13,11,9,4,6,5,7,8,10,12,14,16,1] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_j3_active : Build ⟨3,3,3,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+0,[],[n+2,n+17,n+15,n+13,n+8,n+10,n+4,n+6]⟩,⟨n+3,[n+5,n+7,n+9,n+11,n+12,n+14,n+16,n+1],[]⟩], [],
    .rfl, .rfl, fresh n [0,3,2,17,15,13,8,10,4,6,5,7,9,11,12,14,16,1] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[z (n+0)]),([n+7],[n+4]),([n+11],[n+8]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+2]),([n+1,n+2,n+0],[n+1,z (n+3),n+6]),([n+5,n+6,n+4],[n+5,n+7,n+10]),([n+9,n+10,n+8],[n+9,n+11,n+13])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))
  · exact List.Perm.map (n+·) (show [3,7,11,12,13,14,15,16,17,1,2,0,5,6,4,9,10,8].Perm [0,3,2,17,15,13,8,10,4,6,5,7,9,11,12,14,16,1] by decide)
  · exact List.Perm.map (fun i => if i = 0 then z (n+0) else if i = 3 then z (n+3) else n+i) (show [0,4,8,12,15,14,17,16,2,1,3,6,5,7,10,9,11,13].Perm [0,3,2,17,15,13,8,10,4,6,5,7,9,11,12,14,16,1] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_j4_active : Build ⟨4,1,4,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+0,[],[n+2,n+17,n+12,n+14,n+8,n+10,n+4,n+6]⟩,⟨n+3,[n+5,n+7,n+9,n+11,n+13,n+15,n+16,n+1],[]⟩], [],
    .rfl, .rfl, fresh n [0,3,2,17,12,14,8,10,4,6,5,7,9,11,13,15,16,1] (by decide), ?_⟩
  intro z
  refine ⟨[([n+3],[z (n+0)]),([n+7],[n+4]),([n+11],[n+8]),([n+15],[n+12]),([n+16,n+17],[n+16,n+2]),([n+1,n+2,n+0],[n+1,z (n+3),n+6]),([n+5,n+6,n+4],[n+5,n+7,n+10]),([n+9,n+10,n+8],[n+9,n+11,n+14]),([n+13,n+14,n+12],[n+13,n+15,n+17])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inl rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))))
  · exact List.Perm.map (n+·) (show [3,7,11,15,16,17,1,2,0,5,6,4,9,10,8,13,14,12].Perm [0,3,2,17,12,14,8,10,4,6,5,7,9,11,13,15,16,1] by decide)
  · exact List.Perm.map (fun i => if i = 0 then z (n+0) else if i = 3 then z (n+3) else n+i) (show [0,4,8,12,16,2,1,3,6,5,7,10,9,11,14,13,15,17].Perm [0,3,2,17,12,14,8,10,4,6,5,7,9,11,13,15,16,1] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_j5_active : Build ⟨5,2,3,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+0,[n+5,n+7,n+1,n+3,n+2,n+4,n+6,n+8],[]⟩,⟨n+9,[n+17,n+15,n+10,n+12,n+11,n+13,n+14,n+16],[]⟩], [],
    .rfl, .rfl, fresh n [0,9,5,7,1,3,2,4,6,8,17,15,10,12,11,13,14,16] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0],[n+1]),([n+4],[n+3]),([n+8],[n+5]),([n+9],[n+10]),([n+13],[n+12]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,z (n+9)]),([n+2,n+3,n+1],[n+2,n+4,n+7]),([n+6,n+7,n+5],[n+6,n+8,z (n+0)]),([n+11,n+12,n+10],[n+11,n+13,n+15])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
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
      (by simp [Marked])))))))))))
  · exact List.Perm.map (n+·) (show [0,4,8,9,13,14,15,16,17,2,3,1,6,7,5,11,12,10].Perm [0,9,5,7,1,3,2,4,6,8,17,15,10,12,11,13,14,16] by decide)
  · exact List.Perm.map (fun i => if i = 0 then z (n+0) else if i = 9 then z (n+9) else n+i) (show [1,3,5,10,12,14,17,16,9,2,4,7,6,8,0,11,13,15].Perm [0,9,5,7,1,3,2,4,6,8,17,15,10,12,11,13,14,16] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_b2_active : Build ⟨0,6,2,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+1,[n+5],[n+0,n+6,n+8,n+10,n+12,n+14,n+16]⟩,⟨n+4,[n+2,n+17,n+15,n+13,n+11,n+9,n+7],[n+3]⟩], [],
    .rfl, .rfl, fresh n [1,4,5,0,6,8,10,12,14,16,2,17,15,13,11,9,7,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+6,n+7],[n+6,n+9]),([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+2]),([n+0,n+1,n+2],[n+0,n+7,z (n+4)]),([n+3,n+4,n+5],[n+3,n+5,z (n+1)])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))))
  · exact List.Perm.map (n+·) (show [6,7,8,9,10,11,12,13,14,15,16,17,0,1,2,3,4,5].Perm [1,4,5,0,6,8,10,12,14,16,2,17,15,13,11,9,7,3] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else if i = 4 then z (n+4) else n+i) (show [6,9,8,11,10,13,12,15,14,17,16,2,0,7,4,3,5,1].Perm [1,4,5,0,6,8,10,12,14,16,2,17,15,13,11,9,7,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_b4_active : Build ⟨0,3,4,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+1,[n+5],[n+0,n+7,n+11,n+6,n+12,n+14,n+16]⟩,⟨n+4,[n+2,n+17,n+15,n+13,n+9,n+10,n+8],[n+3]⟩], [],
    .rfl, .rfl, fresh n [1,4,5,0,7,11,6,12,14,16,2,17,15,13,9,10,8,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+2]),([n+0,n+1,n+2],[n+0,n+8,z (n+4)]),([n+3,n+4,n+5],[n+3,n+5,z (n+1)]),([n+6,n+7,n+8],[n+6,n+13,n+10]),([n+9,n+10,n+11],[n+9,n+11,n+7])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))
  · exact List.Perm.map (n+·) (show [12,13,14,15,16,17,0,1,2,3,4,5,6,7,8,9,10,11].Perm [1,4,5,0,7,11,6,12,14,16,2,17,15,13,9,10,8,3] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else if i = 4 then z (n+4) else n+i) (show [12,15,14,17,16,2,0,8,4,3,5,1,6,13,10,9,11,7].Perm [1,4,5,0,7,11,6,12,14,16,2,17,15,13,9,10,8,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_b6_active : Build ⟨0,0,6,0,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+1,[n+5],[n+0,n+7,n+11,n+6,n+13,n+17,n+12]⟩,⟨n+4,[n+2,n+15,n+16,n+14,n+9,n+10,n+8],[n+3]⟩], [],
    .rfl, .rfl, fresh n [1,4,5,0,7,11,6,13,17,12,2,15,16,14,9,10,8,3] (by decide), ?_⟩
  intro z
  refine ⟨[([n+0,n+1,n+2],[n+0,n+8,z (n+4)]),([n+3,n+4,n+5],[n+3,n+5,z (n+1)]),([n+6,n+7,n+8],[n+6,n+14,n+10]),([n+9,n+10,n+11],[n+9,n+11,n+7]),([n+12,n+13,n+14],[n+12,n+2,n+16]),([n+15,n+16,n+17],[n+15,n+17,n+13])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked])))))))
  · exact List.Perm.map (n+·) (show [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17].Perm [1,4,5,0,7,11,6,13,17,12,2,15,16,14,9,10,8,3] by decide)
  · exact List.Perm.map (fun i => if i = 1 then z (n+1) else if i = 4 then z (n+4) else n+i) (show [0,8,4,3,5,1,6,14,10,9,11,7,12,2,16,15,17,13].Perm [1,4,5,0,7,11,6,13,17,12,2,15,16,14,9,10,8,3] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

theorem L14_9_extra_active : Build ⟨0,5,0,2,0⟩ [9,9] [] := by
  intro n
  refine ⟨[⟨n+2,[n+0],[n+1,n+8,n+10,n+12,n+14,n+16,n+7]⟩,⟨n+6,[n+4,n+17,n+15,n+13,n+11,n+9,n+3],[n+5]⟩], [],
    .rfl, .rfl, fresh n [2,6,0,1,8,10,12,14,16,7,4,17,15,13,11,9,3,5] (by decide), ?_⟩
  intro z
  refine ⟨[([n+8,n+9],[n+8,n+11]),([n+10,n+11],[n+10,n+13]),([n+12,n+13],[n+12,n+15]),([n+14,n+15],[n+14,n+17]),([n+16,n+17],[n+16,n+4]),([n+0,n+1,n+2,n+3],[n+0,z (n+2),n+1,n+9]),([n+5,n+6,n+7,n+4],[n+5,n+7,n+3,z (n+6)])], ⟨?_,.rfl,?_,?_⟩, ?_⟩
  · exact (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (push ⟨Nat.zero_lt_succ _,rfl,.inr rfl⟩
      (by simp [Marked]))))))))
  · exact List.Perm.map (n+·) (show [8,9,10,11,12,13,14,15,16,17,0,1,2,3,5,6,7,4].Perm [2,6,0,1,8,10,12,14,16,7,4,17,15,13,11,9,3,5] by decide)
  · exact List.Perm.map (fun i => if i = 2 then z (n+2) else if i = 6 then z (n+6) else n+i) (show [8,11,10,13,12,15,14,17,16,4,0,2,1,9,5,7,3,6].Perm [2,6,0,1,8,10,12,14,16,7,4,17,15,13,11,9,3,5] by decide)
  · intro r f hr hf
    simp only [red,blue,List.map_cons,List.map_nil,rcons,Loop,Arc,id_eq] at hr hf
    simp only [rcons,rnil,Loop,Arc,Port.live, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, true_and]
    grind

end Thompson.Seeds
