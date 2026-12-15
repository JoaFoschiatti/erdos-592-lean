import Componer

/-!
# Descripciones de un único instante y de una pieza individual
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

variable {G M : Type} {L d n : ℕ} {D : G → Adorno M}
  {Z : G → Banda} {C : Compatible G} {a b i : Actor} {f : Guion M}
  {p : Pista} {x y : Option M} {s : Senal} {l : List M}

def Uniforme (L : Nat) (f : Guion M) (D : G → Adorno M) (Z : G → Banda) :=
  ∀ s : Letra L, ∃ g, Z g ⊆ {s.val} ∧ ∀ m,
    D g m (List.replicate ((f m).length+1) s.val)

def Muestra (D : G → Adorno M) (Z : G → Banda) (g : G)
    (p : Pista) (a : Actor) (x : Option M) :=
  ∀ m, x=some m → D g m (fotos a p) ∧ Z g ⊆ huella a p

def Describe (d L : ℕ) (f : Guion M) (D : G → Adorno M)
    (Z : G → Banda) (C : Compatible G) :=
  ∀ (i a b : Actor) (p : Pista) (x y : Option M), p≠[] → Serie i a b L p →
    Interno d p → coincide f x (alturas a p) → coincide f y (alturas b p) →
    ∃ g h, Muestra D Z g p a x ∧ Muestra D Z h p b y ∧
      (x≠none → y≠none → C i a b g h)

theorem uniforme_inicial (L : ℕ) :
    Uniforme (G:=Letra L) L (fun _ : Unit => []) da_letra region_letra :=
  fun s => ⟨s,Set.Subset.rfl,fun _ => rfl⟩

theorem un_punto (h : Serie i a b L p) (k : Interno 1 p) (e : p≠[]) :
    ∃ z, p=[z] := by
  cases p with
  | nil => contradiction
  | cons z p =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons y t =>
      have u := (h.1 y (by simp)).1
      have v := k y List.mem_cons_self
      omega

theorem muestra_punto {z : Punto} (u : z.2.tiempo<L)
    (w : coincide (fun _ : Unit => []) x' (alturas a [z])) :
    Muestra da_letra region_letra (⟨z.2,u⟩ : Letra L) [z] a x' := by
  intro m e
  subst x'
  obtain ⟨_,v⟩ := w
  cases h : z.2.evento.cede a
  · simp [alturas,h,subirDato] at v
  have f : fotos a [z]=[z.2] := by simp [fotos,h]
  exact ⟨f,by intro s hs;rw [huella,Set.mem_ofPred_eq,f];exact List.mem_singleton.mpr hs⟩

theorem punto_visible {z : Punto} {x : Option Unit}
    (w : coincide (fun _ : Unit => []) x (alturas a [z])) (h : x≠none) :
    z.2.evento.cede a=true := by
  cases x with
  | none => contradiction
  | some m =>
    obtain ⟨_,v⟩ := w
    cases e : z.2.evento.cede a
    · simp [alturas,e,subirDato] at v
    rfl

theorem describe_hoja (L : ℕ) :
    Describe 1 L (fun _ : Unit => []) da_letra region_letra (par_letra L) := by
  intro i a b p x y e h k w z
  obtain ⟨s,rfl⟩ := un_punto h k e
  obtain ⟨_,t,ac,n,_⟩ := h.1 _ List.mem_cons_self
  exact ⟨_,_,muestra_punto t w,muestra_punto t z,fun u v =>
    ⟨rfl,ac,n,punto_visible w u,punto_visible z v⟩⟩

theorem igual_todas {g : G} (h : ∀ m, D g m (List.replicate ((f m).length+1) s))
    (d : ℕ) (l : List M) :
    decora D (List.replicate l.length g) l (List.replicate (tiras d f l).length s) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    rw [List.length_cons,List.replicate_succ,tiras_cons,List.length_cons,List.length_append]
    refine ⟨_,h m,_,ih,?_⟩
    rw [← List.replicate_add]
    congr 1
    omega

theorem todo_privado {g : G} (h : ∀ m, D g m (List.replicate ((f m).length+1) s))
    (d : ℕ) (u : l≠[]) :
    lee D [varias g] l (List.replicate (tiras d f l).length s) := by
  refine ⟨_,?_,igual_todas h d l⟩
  refine ⟨[],rfl,l.length-1,?_⟩
  have n : 0 < l.length := List.length_pos_of_ne_nil u
  rw [List.append_nil,Nat.sub_add_cancel n]

theorem Uniforme.subir (h : Uniforme L f D Z) (d : ℕ) (k : 0<n) :
    Uniforme L (escalones d f) (lee_grupo D) (zonas Z n) := by
  intro s
  obtain ⟨g,z,e⟩ := h s
  let t := List.replicate (n-1) (none : Casilla G)
  let u : Pauta G n := ⟨[varias g]++t,by simp [t];omega⟩
  have r : region Z t = ∅ := by
    have v : ∀ m, region Z (List.replicate m none) = ∅ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ];exact ih
    exact v _
  refine ⟨u,?_,?_⟩
  · change region Z ([varias g]++t) ⊆ _
    rw [region_unir,r]
    simpa [region,varias] using z
  intro m
  have a : lee D t [] [] := (Reune.llena (G:=G) (M:=M) (D:=D) (Z:=Z)
    (C:=fun _ _ _ _ _ => True) (i:=0) (a:=1) (b:=2) (n-1)).primera
  have b := lee_unir (todo_privado e d m.property) a
  rw [List.append_nil,List.append_nil,tiras_cabeza,List.length_cons] at b
  exact b

theorem solo_una {g : G} {x : M} {r : Lista} (e : D g x r) :
    lee D [sola g] [x] r :=
  ⟨[g],⟨[],rfl,rfl⟩,r,e,[],⟨rfl,rfl⟩,(List.append_nil _).symm⟩

theorem solo_varias {g : G} {x : M} {r : Lista} (e : D g x r) :
    lee D [varias g] [x] r :=
  ⟨[g],⟨[],rfl,0,rfl⟩,r,e,[],⟨rfl,rfl⟩,(List.append_nil _).symm⟩

def suyos {M : Type} (x : Option M) := x.toList

theorem sola_region {g : G} {v : Bool} {T : Banda} (h : Z g ⊆ T) :
    region Z [some (v,g)] ⊆ T :=
  Set.union_subset h (Set.empty_subset _)

theorem una_pieza (u : Describe d L f D Z C) (e : p≠[]) (z : Serie i a b L p)
    (r : Interno d p) (h : coincide f x (alturas a p)) (k : coincide f y (alturas b p)) :
    ∃ t w, Reune D Z C i a b p (suyos x) (suyos y) [t] [w] := by
  obtain ⟨g,j,m,n,v⟩ := u i a b p x y e z r h k
  cases x with
  | none =>
    have no := fotos_vacias.mpr (show alturas a p=[] from h)
    cases y with
    | none => exact (z.alguien e ⟨no,fotos_vacias.mpr k⟩).elim
    | some y =>
      obtain ⟨dy,hy⟩ := n y rfl
      exact ⟨none,varias j,.der (fun s hs => z.girar.exclusiva no s (hy hs)) (precede_a_vacia _) .nil,
        ⟨[],rfl,rfl,no⟩,solo_varias dy,Set.empty_subset _,sola_region hy⟩
  | some x =>
    obtain ⟨dx,hx⟩ := m x rfl
    cases y with
    | none =>
      have no := fotos_vacias.mpr (show alturas b p=[] from k)
      exact ⟨varias g,none,.izq (fun s hs => z.exclusiva no s (hx hs)) (precede_a_vacia _) .nil,
        solo_varias dx,⟨[],rfl,rfl,no⟩,sola_region hx,Set.empty_subset _⟩
    | some y =>
      obtain ⟨dy,hy⟩ := n y rfl
      exact ⟨sola g,sola j,.ambos (v (by simp) (by simp)) (precede_a_vacia _)
        (precede_a_vacia _) .nil,solo_una dx,solo_una dy,sola_region hx,sola_region hy⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.una_pieza
