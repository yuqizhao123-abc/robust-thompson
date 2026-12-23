import Thompson.Words

/-! Merging marked cycles and restoring fixed points (Lemma 4 and Corollary 5).
Only the sufficient direction of Lemma 4 is needed.
-/
namespace Thompson
namespace MergeProof
open List

/-- The source and product words, before choosing an order for their lengths. -/
structure State (s : Pieces) (t : Forest) : Prop where
  uniq : (red s).flatten.Nodup
  bperm : (blue s).flatten.Perm (red s).flatten
  tperm : t.flatten.Perm (red s).flatten
  marks : Marked s
  reads : Follows s t

variable {s u : Pieces} {t : Forest}

theorem State.reorder (h : State s t) (p : s.Perm u) : State u t := by
  have a := (p.map Prod.fst).flatten
  have b := (p.map Prod.snd).flatten
  refine ⟨a.nodup h.uniq, b.symm.trans (h.bperm.trans a), h.tperm.trans a,
    fun z hz => h.marks z (p.mem_iff.mpr hz), ?_⟩
  exact fun r f hr hf => h.reads r f
    (fun w hw => hr w ((p.map Prod.fst).mem_iff.mp hw))
    (fun w hw => hf w ((p.map Prod.snd).mem_iff.mp hw))

private def flip (x y z : Nat) := if z = x then y else if z = y then x else z

private theorem invol (x y z : Nat) : flip x y (flip x y z) = z := by
  simp only [flip]; split <;> split <;> simp_all

private theorem cancelArc {r f : Label} {x y a b : Nat} {xs : Word}
    (h : Arc (flip x y ∘ r) (flip x y ∘ f) (flip x y a) xs (flip x y b)) :
    Arc r f a xs b := by
  induction xs generalizing a with
  | nil =>
    simp only [Arc] at h ⊢
    simpa only [invol] using congrArg (flip x y) h
  | cons z zs ih =>
    simp only [Arc, Function.comp_apply] at h ⊢
    exact ⟨by simpa only [invol] using congrArg (flip x y) h.1, ih h.2⟩

private theorem fixArc {r : Label} {x y a b : Nat} {xs : Word}
    (h : Arc id r a xs b) (nx : x ∉ xs) (ny : y ∉ xs) :
    Arc id (flip x y ∘ r) (flip x y a) xs (flip x y b) := by
  induction xs generalizing a with
  | nil => simp only [Arc] at h ⊢; exact congrArg _ h
  | cons z zs ih =>
    simp only [Arc, id_eq, Function.comp_apply] at h ⊢
    simp only [mem_cons, not_or] at nx ny
    exact ⟨by simp [h.1, flip, Ne.symm nx.1, Ne.symm ny.1], ih h.2 nx.2 ny.2⟩

private theorem cutArc {r : Label} {a y b : Nat} {xs ys : Word}
    (h : Arc id r a (xs ++ y :: ys) b) : Arc id r a xs y ∧ Arc id r (r y) ys b := by
  induction xs generalizing a with
  | nil => simpa [Arc] using h
  | cons z zs ih =>
    simp only [cons_append, Arc] at h ⊢
    have hp := ih h.2
    exact ⟨⟨h.1,hp.1⟩,hp.2⟩

/-- Undo concatenation by interchanging the two marked heads. -/
private theorem unsplice {r : Label} {x y : Nat} {xs ys : Word} {T : Forest}
    (nd : ((x::xs) ++ (y::ys) ++ T.flatten).Nodup)
    (h : Reads id r (((x::xs) ++ (y::ys)) :: T)) :
    Reads id (flip x y ∘ r) ((x::xs) :: (y::ys) :: T) := by
  have d := nodup_append.mp nd
  have e := nodup_append.mp d.1
  have c := cutArc (show Arc id r (r x) (xs ++ y :: ys) x from h ((x::xs) ++ y :: ys) (by simp))
  have hx := (nodup_cons.mp e.1).1
  have hy := (nodup_cons.mp e.2.1).1
  have hxy : x ∉ ys := fun h => e.2.2 x (by simp) x (by simp [h]) rfl
  have hyx : y ∉ xs := fun h => e.2.2 y (by simp [h]) y (by simp) rfl
  intro w hw
  rcases mem_cons.mp hw with rfl | hw
  · simp only [Loop, Function.comp_apply, id_eq]
    have h₁ := fixArc c.1 hx hyx
    rwa [show flip x y y = x by simp [flip]] at h₁
  rcases mem_cons.mp hw with rfl | hw
  · simp only [Loop, Function.comp_apply, id_eq]
    simpa [show flip x y x = y by simp [flip]] using fixArc c.2 hxy hy
  have nx : x ∉ w := fun hx => d.2.2 x (by simp) x (mem_flatten.mpr ⟨w,hw,hx⟩) rfl
  have ny : y ∉ w := fun hy => d.2.2 y (by simp) y (mem_flatten.mpr ⟨w,hw,hy⟩) rfl
  have l := h w (mem_cons_of_mem _ hw)
  cases w with
  | nil => exact False.elim l
  | cons z zs =>
    simp only [mem_cons,not_or] at nx ny
    have h' := fixArc (show Arc id r (r z) zs z from l) nx.2 ny.2
    rw [show flip x y z = z by simp [flip,Ne.symm nx.1,Ne.symm ny.1]] at h'
    exact h'

private theorem splice {x y : Nat} {a b c d : Word}
    (h : State (((x::a),(x::b)) :: ((y::c),(y::d)) :: s) t) :
    State (((x::a) ++ (y::c), (x::b) ++ (y::d)) :: s) t := by
  have r : (red (((x::a) ++ (y::c), (x::b) ++ (y::d)) :: s)).flatten =
      (red (((x::a),(x::b)) :: ((y::c),(y::d)) :: s)).flatten := by simp [red]
  have f : (blue (((x::a) ++ (y::c), (x::b) ++ (y::d)) :: s)).flatten =
      (blue (((x::a),(x::b)) :: ((y::c),(y::d)) :: s)).flatten := by simp [blue]
  refine ⟨r.symm ▸ h.uniq, by rw [r,f]; exact h.bperm, by rw [r]; exact h.tperm, ?_, ?_⟩
  · intro p hp
    rcases mem_cons.mp hp with rfl | hp
    · have e := (h.marks ((x::a),(x::b)) (by simp)).2.1
      have g := (h.marks ((y::c),(y::d)) (by simp)).2.1
      simp [Good] at e g ⊢
      omega
    · exact h.marks p (by simp [hp])
  · intro R F hr hf w hw
    have u : ((x::a) ++ (y::c) ++ (red s).flatten).Nodup := by
      simpa [red] using h.uniq
    have v : ((x::b) ++ (y::d) ++ (blue s).flatten).Nodup := by
      simpa [blue] using h.bperm.symm.nodup h.uniq
    have e := h.reads _ _ (unsplice u hr) (unsplice v hf) w hw
    cases w with
    | nil => exact False.elim e
    | cons z zs => exact cancelArc e

/-- A piece is usable for merging when the two initial points coincide. -/
def Ready (s : Pieces) := ∀ p ∈ s, p.1.head? = p.2.head?

private theorem heads {p : Word × Word} (g : Good p) (e : p.1.head? = p.2.head?) :
    ∃ x a b, p = (x::a, x::b) := by
  rcases p with ⟨(_|⟨x,a⟩),(_|⟨y,b⟩)⟩ <;> simp [Good] at g e
  subst y
  exact ⟨x,a,b,rfl⟩

/-- Combine a whole group into a single marked piece, leaving the context untouched. -/
private theorem gather (left : Pieces) (rd : Ready left)
    (pos : 0 < (sizes (red left)).sum) (h : State (left ++ s) t) :
    ∃ p : Word × Word, p.1.length = (sizes (red left)).sum ∧
      p.1.head? = p.2.head? ∧ State (p::s) t := by
  induction left generalizing s with
  | nil => simp [red,sizes] at pos
  | cons v vs ih =>
    have hv := rd v (by simp)
    obtain ⟨x,a,b,rfl⟩ := heads (h.marks v (by simp)) hv
    by_cases hne : vs = []
    · subst vs
      exact ⟨_, by simp [sizes, red], hv, h⟩
    have rest : Ready vs := fun z hz => rd z (mem_cons_of_mem _ hz)
    have pp : 0 < (sizes (red vs)).sum := by
      cases vs with
      | nil => contradiction
      | cons w ws =>
        have g := (h.marks w (by simp)).1
        simp [sizes,red]
        omega
    have h' : State (vs ++ ((x::a),(x::b)) :: s) t := h.reorder perm_middle.symm
    obtain ⟨p,plen,pe,hp⟩ := ih rest pp h'
    obtain ⟨y,c,d,rfl⟩ := heads (hp.marks p (by simp)) pe
    refine ⟨((x::a)++(y::c), (x::b)++(y::d)), ?_, rfl, ?_⟩
    · simp [red,sizes] at plen ⊢
      omega
    · exact splice (hp.reorder (.swap _ _ _))

/-- Extract any prescribed sublist of lengths, retaining a permutation certificate. -/
private theorem extract (ds es : List Nat) (h : (sizes (red s)).Perm (ds ++ es)) :
    ∃ l r : Pieces, s.Perm (l ++ r) ∧ sizes (red l) = ds ∧ (sizes (red r)).Perm es := by
  induction ds generalizing s with
  | nil => exact ⟨[],s,.rfl,rfl,h⟩
  | cons d ds ih =>
    have hd : d ∈ sizes (red s) := h.mem_iff.mpr (by simp)
    simp only [sizes,red,mem_map] at hd
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hd
    obtain ⟨v,w,rfl⟩ := mem_iff_append.mp hp
    have pm : (v ++ p :: w).Perm (p :: (v ++ w)) := perm_middle
    have q := (((pm.map Prod.fst).map length).symm.trans h).cons_inv
    obtain ⟨l,r,pr,pl,pe⟩ := ih q
    exact ⟨p::l,r,pm.trans (pr.cons p),congrArg (List.cons p.1.length) pl,pe⟩

private theorem partsAdd (a b : Counts) : (a+b).parts.Perm (a.parts++b.parts) := by
  rw [perm_iff_count]; intro i
  simp only [Counts.parts, Counts.one_add, Counts.two_add, Counts.three_add, Counts.four_add,
    Counts.five_add, count_append, count_replicate]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem sumRep (n v : Nat) : (replicate n v).sum = v * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [replicate_succ,sum_cons,ih,Nat.mul_succ,Nat.add_comm]

private theorem sumApp (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a <;> simp_all [Nat.add_assoc]

private theorem sumParts (a : Counts) : a.parts.sum = a.mass := by
  simp only [Counts.parts, Counts.mass, sumApp, sumRep, Nat.one_mul]

/-- First deal with the case in which all remaining pieces have marks. -/
private theorem packReady {a : Counts} {ds : List Nat} (hp : Pack a ds) (hd : Pos ds)
    (rd : Ready s) (hsize : (sizes (red s)).Perm a.parts) (h : State (s ++ u) t) :
    ∃ out : Pieces, (sizes (red out)).Perm ds ∧ State (out ++ u) t := by
  induction hp generalizing s u with
  | nil =>
    have hs : sizes (red s) = [] := hsize.eq_nil
    simp [sizes,red] at hs
    subst s
    exact ⟨[],.rfl,h⟩
  | @cons a b d ds mass _ ih =>
    obtain ⟨left,right,perm,ls,rs⟩ := extract _ _ (hsize.trans (partsAdd a b))
    have h' : State (left ++ (right ++ u)) t := by
      rw [← append_assoc]
      exact h.reorder (perm.append_right _)
    have lr : Ready left := fun z hz => rd z (perm.mem_iff.mpr (by simp [hz]))
    have rr : Ready right := fun z hz => rd z (perm.mem_iff.mpr (by simp [hz]))
    have dim : (sizes (red left)).sum = d := by rw [ls,sumParts,mass]
    obtain ⟨p,ps,_,hc⟩ := gather left lr (by rw [dim]; exact hd d (by simp)) h'
    have hc' := hc.reorder (perm_middle (l₁:=right) (l₂:=u)).symm
    obtain ⟨out,po,st⟩ := ih (fun x hx => hd x (mem_cons_of_mem _ hx)) rr rs hc'
    refine ⟨p :: out,?_,st.reorder perm_middle⟩
    change (p.1.length :: sizes (red out)).Perm (d :: ds)
    rw [ps,dim]
    exact po.cons d

private def one : Counts := ⟨1,0,0,0,0⟩

/-- Any bin of size one consumes precisely one singleton. -/
private theorem dropOne {a ds} (hp : Pack a ds) (h : 0 < ones ds) :
    ∃ es b, ds.Perm (1 :: es) ∧ a = one + b ∧ Pack b es := by
  induction hp with
  | nil => simp [ones] at h
  | @cons a b d ds mass tail ih =>
    by_cases he : d = 1
    · rw [he] at mass ⊢
      have ha : a = one := by
        simp only [Counts.mass] at mass
        apply Counts.ext <;> simp only [one] <;> omega
      exact ⟨ds,b,.rfl,by rw [ha],tail⟩
    · obtain ⟨es,c,pp,eq,pc⟩ := ih (by simpa [ones,count_cons_of_ne he] using h)
      refine ⟨d::es,a+c,(pp.cons d).trans (.swap _ _ _),?_,.cons mass pc⟩
      rw [eq, ← Counts.add_assoc, Counts.add_comm a one, Counts.add_assoc]

/-- Protect the original singletons, whose two heads need not coincide. -/
private theorem packOld {a ds} (old : Pieces) (hp : Pack a ds) (hd : Pos ds)
    (ho : ∀ p ∈ old, p.1.length = 1) (bound : old.length ≤ ones ds)
    (rd : Ready s) (hsize : (sizes (red (old ++ s))).Perm a.parts)
    (h : State ((old ++ s) ++ u) t) :
    ∃ out : Pieces, (sizes (red out)).Perm ds ∧ State (out ++ u) t := by
  induction old generalizing u a ds with
  | nil => exact packReady hp hd rd hsize h
  | cons v vs ih =>
    have hv := ho v (by simp)
    obtain ⟨es,b,perm,eq,pb⟩ := dropOne hp (by simp only [length_cons] at bound; omega)
    have pos : Pos es := fun x hx => hd x (perm.mem_iff.mpr (mem_cons_of_mem _ hx))
    have less : vs.length ≤ ones es := by
      have ep := perm.count_eq 1
      simp only [ones,length_cons,count_cons_self] at ep bound ⊢
      omega
    rw [eq] at hsize
    have hsize' := hsize.trans (partsAdd one b)
    change (v.1.length :: sizes (red (vs ++ s))).Perm (1 :: b.parts) at hsize'
    rw [hv] at hsize'
    have h' : State ((vs ++ s) ++ v :: u) t := h.reorder perm_middle.symm
    obtain ⟨out,po,st⟩ := ih pb pos (fun p h => ho p (mem_cons_of_mem _ h)) less
      hsize'.cons_inv h'
    refine ⟨v::out,?_,st.reorder perm_middle⟩
    change (v.1.length :: sizes (red out)).Perm ds
    rw [hv]
    exact (po.cons 1).trans perm.symm

private theorem fresh (xs : List Nat) : xs.sum + 1 ∉ xs := by
  intro hx
  obtain ⟨p,q,eq⟩ := mem_iff_append.mp hx
  have h := congrArg List.sum eq
  rw [sumApp, sum_cons] at h
  omega

private theorem fixed (h : State s t) (z : Nat) (hz : z ∉ (red s).flatten) :
    State (([z],[z]) :: s) ([z] :: t) := by
  refine ⟨nodup_cons.mpr ⟨hz,h.uniq⟩, h.bperm.cons z, h.tperm.cons z, ?_, ?_⟩
  · intro p hp
    rcases mem_cons.mp hp with rfl | hm
    · simp [Good]
    · exact h.marks _ hm
  · intro r f hr hf w hw
    rcases mem_cons.mp hw with rfl | hm
    · have hx : r z = z := hr [z] (by simp [red])
      have hy : f z = z := hf [z] (by simp [blue])
      exact hy.trans hx.symm
    · exact h.reads r f (fun x hx => hr x (mem_cons_of_mem _ hx))
        (fun x hx => hf x (mem_cons_of_mem _ hx)) w hm

private theorem extend (k : Nat) (h : State (s ++ u) t) (rd : Ready s) :
    ∃ v t', Ready v ∧ sizes (red v) = replicate k 1 ++ sizes (red s) ∧
      sizes t' = replicate k 1 ++ sizes t ∧ State (v ++ u) t' := by
  induction k with
  | zero => exact ⟨s,t,rd,rfl,rfl,h⟩
  | succ k ih =>
    obtain ⟨v,t',rv,vs,ts,st⟩ := ih
    let z := (red (v ++ u)).flatten.sum + 1
    refine ⟨([z],[z]) :: v, [z] :: t', ?_, ?_, ?_, fixed st z (fresh _)⟩
    · intro p hp
      rcases mem_cons.mp hp with rfl | h'
      · rfl
      · exact rv _ h'
    · rw [replicate_succ,cons_append,←vs]; rfl
    · rw [replicate_succ,cons_append,←ts]; rfl


/-- Restore the singleton points, then merge according to the prescribed bins. -/
theorem restore (ds ν : List Nat) (a : Counts) (k : Nat) (hd : Pos ds)
    (h : Square a.parts ν) (hp : Pack (a + ⟨k,0,0,0,0⟩) ds)
    (hf : a.one ≤ ones ds) : Square ds (ν ++ replicate k 1) := by
  obtain ⟨s,t,nd,bp,tp,m,ps,pt,fol⟩ := h
  have st : State s t := ⟨nd,bp,tp,m,fol⟩
  let rest := replicate a.two 2 ++ (replicate a.three 3 ++
    (replicate a.four 4 ++ replicate a.five 5))
  have parts : a.parts = replicate a.one 1 ++ rest := by simp [Counts.parts,rest]
  rw [parts] at ps
  obtain ⟨old,usable,perm,os,us⟩ := extract _ _ ps
  have ho : ∀ p ∈ old, p.1.length = 1 := by
    intro p hp
    have h' : p.1.length ∈ sizes (red old) :=
      mem_map.mpr ⟨_,mem_map.mpr ⟨_,hp,rfl⟩,rfl⟩
    rw [os] at h'
    exact (mem_replicate.mp h').2
  have bound : old.length ≤ ones ds := by
    have eq := congrArg List.length os
    simp [sizes, red] at eq
    omega
  have rd : Ready usable := by
    intro p hu
    have g := m p (perm.mem_iff.mpr (by simp [hu]))
    rcases g.2.2 with he | he
    · have h1 := us.mem_iff.mp (mem_map.mpr ⟨_,mem_map.mpr ⟨_,hu,rfl⟩,rfl⟩)
      change p.1.length ∈ rest at h1
      simp [rest,he,mem_replicate] at h1
    · exact he
  obtain ⟨v,t',rv,vs,ts,st'⟩ := extend k (st.reorder (perm.trans perm_append_comm)) rd
  have hsz : (sizes (red (old ++ v))).Perm (a + ⟨k,0,0,0,0⟩).parts := by
    have spp : sizes (red (old ++ v)) = sizes (red old) ++ sizes (red v) := by
      simp [sizes,red]
    rw [spp,vs]
    apply Perm.trans _ (partsAdd a ⟨k,0,0,0,0⟩).symm
    rw [parts,os]
    have e : Counts.parts ⟨k,0,0,0,0⟩ = replicate k 1 := by simp [Counts.parts]
    rw [e,append_assoc]
    exact Perm.append_left _ (perm_append_comm.trans (us.append_right _))
  have ss : State ((old ++ v) ++ []) t' := by
    rw [append_nil]
    exact st'.reorder perm_append_comm
  obtain ⟨out,po,st''⟩ := packOld old hp hd ho bound rv hsz ss
  rw [append_nil] at st''
  refine ⟨out,t',st''.uniq,st''.bperm,st''.tperm,st''.marks,po,?_,st''.reads⟩
  rw [ts]
  exact perm_append_comm.trans (pt.append_right _)

end MergeProof

theorem merge (ds ν : List Nat) (a : Counts) (k : Nat) (hd : Pos ds)
    (h : Square a.parts ν) (hp : Pack (a + ⟨k,0,0,0,0⟩) ds)
    (hf : a.one ≤ ones ds) : Square ds (ν ++ List.replicate k 1) :=
  MergeProof.restore ds ν a k hd h hp hf

end Thompson
