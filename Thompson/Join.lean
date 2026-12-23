import Thompson.Open
namespace Thompson.OpenProof
open List

theorem labels_perm {ps qs : List Port} (h : ps.Perm qs) (t : Forest) (z : Label) :
    (labels ps t z).Perm (labels qs t z) :=
  (h.map _).append ((h.flatMap_right Port.rest).append_right _)

theorem rearrange {a ps qs t z s} (h : Shape a ps t z s) (p : List.Perm ps qs) :
    Shape a qs t z s :=
  ⟨h.1,h.2.1,h.2.2.1.trans (labels_perm p t id),h.2.2.2.trans (labels_perm p t z)⟩

theorem insert_labels (p w : Port) (ps : List Port) (t u : Forest)
    (z g : Label) (y : Nat) (hz : ∀ v ∈ ps, g v.x = z v.x)
    (h : ([(g p.x),y]).Perm [z p.x,w.x]) :
    (labels (p::ps) t g ++ labels [w] u (fun _ => y)).Perm
      (labels (p.insert w::ps) (t++u) z) := by
  have e : ps.map (fun v => g v.x) = ps.map (fun v => z v.x) := map_congr_left hz
  rw [perm_iff_count] at *
  intro i
  specialize h i
  simp [labels,body,Port.insert,Port.rest,e,count_cons] at *
  omega

/-- A connector inserts the two opened target cycles in the first path.
The second path of the active cycle is unchanged. -/
theorem grow {a b d A D k E} (h : Build a (d::A) D) (g : Link b k E) :
    Build (a+b) ((d+k)::A) (D++E) := by
  intro n
  obtain ⟨ps,t,hp,ht,hf,H⟩ := h n
  obtain ⟨p,pm,pd⟩ := mem_map.mp (hp.mem_iff.mpr mem_cons_self)
  obtain ⟨l,r,rfl⟩ := append_of_mem pm
  let vs := l ++ r
  have ep : (l++p::r).Perm (p::vs) := perm_middle
  have dp : (vs.map Port.size).Perm A := by
    have := (ep.symm.map Port.size).trans hp
    rw [map_cons,pd] at this
    exact this.cons_inv
  have fp := fresh_perm hf (labels_perm ep t id)
  obtain ⟨w,u,hk,hu,wf,G⟩ := g (n+(labels (p::vs) t id).sum+1)
  have sz : (p.insert w).size = d+k := by
    simp [Port.insert,Port.size,Port.word,Port.rest] at *; omega
  refine ⟨p.insert w::vs,t++u,by rw [map_cons,sz]; exact dp.cons _,
    by unfold sizes; rw [map_append]; exact ht.append hu,?_,?_⟩
  · exact fresh_perm (fresh_union fp wf)
      (insert_labels p w vs t u id id w.x (fun _ _ => rfl) .rfl)
  intro z
  let z' := fun x => if x = p.x then w.x else z x
  have pe : z' p.x = w.x := if_pos rfl
  have ve : ∀ v ∈ vs, z' v.x = z v.x := by
    intro v hv
    have ne : v.x ≠ p.x := by
      intro he
      have nd := fp.1
      simp only [labels,map_cons,id_eq,cons_append,nodup_cons] at nd
      exact nd.1 (mem_append.mpr (.inl (mem_map.mpr ⟨v,hv,he⟩)))
    exact if_neg ne
  obtain ⟨s,hs,hh⟩ := H z'
  obtain ⟨w',hw,gg⟩ := G (z p.x)
  have sw : [z' p.x,z p.x].Perm [z p.x,w.x] := by rw [pe]; exact .swap ..
  refine ⟨s++w',shape_join (rearrange hs ep) hw
    (insert_labels p w vs t u id id w.x (fun _ _ => rfl) .rfl)
    (insert_labels p w vs t u z z' _ ve sw),?_⟩
  intro R F hr hF
  simp only [red,blue,map_append,reads_append] at hr hF
  obtain ⟨ht',hl⟩ := hh R F hr.1 hF.1
  obtain ⟨hu',ha,hb⟩ := gg R F hr.2 hF.2
  refine ⟨reads_append.mpr ⟨ht',hu'⟩,?_⟩
  intro v hv
  rcases mem_cons.mp hv with rfl|h'
  · obtain ⟨h₁,h₂⟩ := hl p (ep.mem_iff.mpr mem_cons_self)
    rw [pe] at h₁
    refine ⟨?_,h₂⟩
    change Arc R F (F (z p.x)) (w.l ++ w.x :: p.l ++ w.u) (z p.x)
    rw [append_assoc,cons_append]
    exact arc_append ha (by rw [Arc]; exact ⟨rfl,arc_append h₁ hb⟩)
  · have := hl v (ep.mem_iff.mpr (mem_cons_of_mem _ h'))
    rwa [ve v h'] at this

end Thompson.OpenProof
