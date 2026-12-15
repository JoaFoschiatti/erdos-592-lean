import ElegirHoja

/-!
# Elección de las posiciones de encuentro en el caso interior

X tiene n+1 hojas e Y tiene n. Si X tiene varios bloques, f es la
cantidad de hojas que precede al último. Si tiene uno solo, f=n.
El bloque de Y que contiene su hoja f termina en la posición g.
Estas dos posiciones fijan las fases de AB.
-/
noncomputable section
namespace Particion592.Interaccion.Espina

variable {x y l t : Forma} {v : Bloque} {n r j w : ℕ}

theorem puesto_ext (h : total x=n+1) (k : total y=n+1) : exterior.admite x y := by
  exact ⟨⟨aBE n,mostrar_ultimo h _ _,bAE n,mostrar_ultimo k _ _,n,rfl,rfl⟩,
    ⟨aCE n,mostrar_primero h _ _,cAE n,mostrar_ultimo k _ _,n,rfl,rfl⟩,
    ⟨bCE n,mostrar_primero h _ _,cBE n,mostrar_primero k _ _,n,rfl,rfl⟩⟩

theorem puesto_vacio : sin.admite [] [] :=
  ⟨⟨[],⟨rfl,rfl⟩,[],⟨rfl,rfl⟩,rfl,rfl⟩,
   ⟨[],⟨rfl,rfl⟩,[],⟨rfl,rfl⟩,rfl,rfl⟩,
   ⟨[],⟨rfl,rfl⟩,[],⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem puesto_uno (h : total x=1) : uno.admite x [] :=
  ⟨⟨_,mostrar_unica h _,[],⟨rfl,rfl⟩,rfl,rfl⟩,
   ⟨_,mostrar_unica h _,[],⟨rfl,rfl⟩,rfl,rfl⟩,
   ⟨[P 1 2 1],by change Tono {P 1 2 1} (total x) _;rw [h];exact tono_rep _ _,[],⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem elegir_B (k : r<total y) :
    ∃ j w, total y=r+1+j+w ∧ BI.iz.lee y (bA r j w) := by
  obtain ⟨l,v,t,m,j,rfl,z,q⟩ := existe_hoja k
  refine ⟨j,total t,?_,?_⟩
  · rw [total_unir,total_cons];omega
  have e := mostrar (x:=l) (v:=v) (y:=t)
    (t:=dosV (P 1 0 0) (P 1 0 8)) (u:=dosV (P 1 0 0) (P 1 0 4))
    q (tono_rep _ _) (tono_rep _ _) (tono_rep _ _) (tono_rep _ _) (D 1 1)
  simpa only [BI,bA,z,rep,List.replicate_add,List.append_assoc,List.cons_append,List.nil_append]
    using e

theorem elegir_A (f : total l=r+1) (a : tam v=j+1+w) :
    (AI false).iz.lee (l++[v]) (aB r j w) := by
  have e := mostrar (x:=l) (v:=v) (y:=[])
    (t:=antesV (P 0 1 0)) (u:=dosV (P 0 1 4) (P 0 1 8))
    a (tono_rep _ _) (tono_vacio _) (tono_rep _ _) (tono_rep _ _) (D 0 5)
  simpa only [AI,Bool.false_eq_true,↓reduceIte,aB,f,List.append_assoc,List.append_nil,
    List.cons_append,List.nil_append] using e

theorem unico_A (a : tam v=n+1) (s : Senal) :
    (Papel.lleno nula (antesV s) (D 0 5)).lee [v] (ultimoDato s (D 0 5) n) := by
  have e := mostrar (x:=[]) (v:=v) (y:=[]) (m:=n) (n:=0) (t:=nula) (u:=antesV s)
    a (tono_vacio _) (tono_vacio _) (tono_rep _ _) (tono_vacio _) (D 0 5)
  simpa only [ultimoDato,List.nil_append,List.append_nil] using e

private theorem armar_dentro {u : Bool} (ex : total x=n+1+1) (ey : total y=n+1)
    (a : (AI u).iz.lee x (aB r j w)) (b : BI.iz.lee y (bA r j w))
    (ac : (AI u).de.lee x (aC n)) : (dentro2 u).admite x y := by
  have fin : (AI u).fin=F 0 10 := by cases u <;> rfl
  refine ⟨⟨_,a,_,b,r,j,w,?_,rfl⟩,
      ⟨_,ac,cA n,mostrar_ultimo ey _ _,n,?_,rfl⟩,
      ⟨bC n,mostrar_primero ex _ _,cB n,mostrar_primero ey _ _,n,rfl,rfl⟩⟩
  all_goals simp only [dentro2,fin]

theorem dentro_admite (ex : total x=n+1+1) (ey : total y=n+1) :
    ∃ u : Bool, (dentro2 u).admite x y := by
  obtain ⟨l,v,rfl⟩ := ult (x:=x) (by omega)
  rw [total_unir,total_cons,total_nil] at ex
  have hv := cabe v
  by_cases h : total l=0
  · obtain rfl := vacia_iff.mp h
    obtain ⟨j,w,g,b⟩ := elegir_B (y:=y) (r:=n) (by omega)
    have e : j=0 := by omega
    have q : w=0 := by omega
    subst j w
    have t : tam v=n+1+1 := by rw [total_nil] at ex;omega
    have eq : total [v]=n+1+1 := by simp [t]
    refine ⟨true,armar_dentro (u:=true) (r:=n) (j:=0) (w:=0) eq ey ?_ b (unico_A t (P 0 2 2))⟩
    simpa only [aB,rep,List.replicate_zero,List.nil_append,List.append_nil,AI,↓reduceIte,ultimoDato] using unico_A t (P 0 1 0)
  obtain ⟨r,f⟩ := Nat.exists_eq_succ_of_ne_zero h
  obtain ⟨j,w,g,b⟩ := elegir_B (y:=y) (r:=r) (by omega)
  have eq : total (l++[v])=n+1+1 := by simpa only [total_unir,total_cons,total_nil] using ex
  exact ⟨false,armar_dentro eq ey (elegir_A f (by omega)) b (mostrar_ultimo eq _ _)⟩

def cinco (j : Fin 5) : Montaje :=
  match j.val with
  | 0 => sin
  | 1 => uno
  | 2 => exterior
  | 3 => dentro2 false
  | _ => dentro2 true

theorem cinco_bastan : Bastan cinco := by
  constructor
  · intro i
    have t : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
      simp only [Fin.ext_iff]
      change i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4
      omega
    rcases t with rfl|rfl|rfl|rfl|rfl
    · exact sin_bien
    · exact uno_bien
    · exact exterior_bien
    · exact interior_bien false
    exact interior_bien true
  intro x y p
  cases h : total y with
  | zero =>
    obtain rfl := vacia_iff.mp h
    rcases p with q|q
    · have e := vacia_iff.mp q
      subst x;exact ⟨0,puesto_vacio⟩
    exact ⟨1,puesto_uno q⟩
  | succ n =>
    rcases p with q|q
    · exact ⟨2,puesto_ext (q.trans h) h⟩
    obtain ⟨u,p⟩ := dentro_admite (x:=x) (y:=y) (n:=n) (by omega) h
    cases u
    · exact ⟨3,p⟩
    exact ⟨4,p⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.cinco_bastan
