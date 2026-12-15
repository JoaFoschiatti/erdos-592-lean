import CalendariosDos

/-!
# Elegir una hoja por su posición en la forma

Las posiciones de los extremos permiten emitir todas las demás marcas
del mismo lado. En el caso interior se necesita distinguir también una
hoja intermedia y, en el otro actor, el final del bloque que la contiene.
-/
noncomputable section
open Set
namespace Particion592.Interaccion.Espina

variable {x y : Forma} {v : Bloque} {s e : Senal} {m n : ℕ}

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (v : Bloque) (x : Forma) : total (v::x)=tam v+total x :=
  peso_cons _ _ _
@[simp] theorem total_unir (x y : Forma) : total (x++y)=total x+total y := peso_append _ _ _

theorem cabe (v : Bloque) : 0<tam v := List.length_pos_of_ne_nil v.property

theorem vacia_iff : total x=0 ↔ x=[] := by
  cases x with
  | nil => simp
  | cons v x =>
    have t := cabe v
    simp [t.ne']

theorem ult (h : 0<total x) : ∃ l v, x=l++[v] := by
  cases x using List.reverseRecOn with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | append_singleton l v => exact ⟨l,v,rfl⟩

theorem existe_hoja (h : m<total y) :
    ∃ l v r j k, y=l++v::r ∧ m=total l+j ∧ tam v=j+1+k := by
  induction y generalizing m with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons b s ih =>
    rw [total_cons] at h
    by_cases u : m<tam b
    · exact ⟨[],b,s,m,tam b-(m+1),rfl,by simp,by omega⟩
    obtain ⟨l,v,r,j,k,e,t,q⟩ := ih (m:=m-tam b) (by omega)
    exact ⟨b::l,v,r,j,k,by rw [e];rfl,by rw [total_cons];omega,q⟩

theorem tono_rep (s : Senal) (n : ℕ) : Tono {s} n (rep n s) :=
  ⟨List.length_replicate,fun _ h => (List.mem_replicate.mp h).2⟩

theorem tono_vacio (S : Banda) : Tono S 0 [] := ⟨rfl,by simp⟩

theorem partes_hoja (h : tam v=m+1+n) :
    ∃ l r : List Unit, v.val=l++()::r ∧ l.length=m ∧ r.length=n := by
  let l := List.replicate m ()
  let r := List.replicate n ()
  refine ⟨l,r,?_,List.length_replicate,List.length_replicate⟩
  apply List.ext_getElem
  · simp only [List.length_append,List.length_cons,l,r,List.length_replicate,← show
      tam v=v.val.length from rfl,h]
    omega
  intro _ _ _
  exact Subsingleton.elim _ _

theorem interno {u : Ventana} {a b : Lista}
    (q : tam v=m+1+n) (l : Tono u.pre m a) (r : Tono u.pos n b) :
    enBloque u e v (a++[e]++b) := by
  obtain ⟨x,y,z,hl,hr⟩ := partes_hoja q
  exact ⟨x,(),y,a,[e],b,z,rfl,by rwa [peso_hojas,hl],rfl,by rwa [peso_hojas,hr]⟩

theorem mostrar {t u : Ventana} {a b p q : Lista}
    (h : tam v=m+1+n) (iz : Tono t.pre (total x) a) (de : Tono t.pos (total y) b)
    (l : Tono u.pre m p) (r : Tono u.pos n q) (e : Senal) :
    (Papel.lleno t u e).lee (x++v::y) (a++(p++[e]++q)++b) :=
  ⟨x,v,y,a,_,b,rfl,rfl,iz,interno h l r,de⟩

theorem mostrar_ultimo (h : total x=n+1) (s e : Senal) :
    (ultimo s e).lee x (ultimoDato s e n) := by
  obtain ⟨l,v,rfl⟩ := ult (x:=x) (by omega)
  simp only [total_unir,total_cons,total_nil] at h
  have nz := cabe v
  have g := mostrar (x:=l) (v:=v) (y:=[]) (m:=tam v-1) (n:=0)
    (t:=antesV s) (u:=antesV s) (by omega) (tono_rep _ _) (tono_vacio _)
    (tono_rep _ _) (tono_vacio _) e
  have eq : n=total l+(tam v-1) := by omega
  simpa only [ultimo,ultimoDato,rep,eq,List.replicate_add,List.append_nil,List.append_assoc] using g

theorem mostrar_primero (h : total x=n+1) (s e : Senal) :
    (primero s e).lee x (primeroDato s e n) := by
  cases x with
  | nil => simp at h
  | cons v l =>
    rw [total_cons] at h
    have nz := cabe v
    have g := mostrar (x:=[]) (v:=v) (y:=l) (m:=0) (n:=tam v-1)
      (t:=despuesV s) (u:=despuesV s) (by omega) (tono_vacio _) (tono_rep _ _)
      (tono_vacio _) (tono_rep _ _) e
    have eq : n=tam v-1+total l := by omega
    simpa only [primero,primeroDato,rep,eq,List.replicate_add,List.nil_append,List.cons_append] using g

theorem mostrar_unica (h : total x=1) (s : Senal) :
    (Papel.lleno nula nula s).lee x [s] := by
  cases x with
  | nil => simp at h
  | cons v l =>
    rw [total_cons] at h
    have nz := cabe v
    have f : total l=0 := by omega
    obtain rfl := vacia_iff.mp f
    exact mostrar (x:=[]) (v:=v) (y:=[]) (m:=0) (n:=0) (t:=nula) (u:=nula)
      (by omega) (tono_vacio _) (tono_vacio _) (tono_vacio _) (tono_vacio _) s

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.existe_hoja
#print axioms Particion592.Interaccion.Espina.mostrar_ultimo
