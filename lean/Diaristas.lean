import Sellos

/-!
# Enlazar los turnos escritos por parejas con las alturas físicas
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

/-- Una vez borrado el tercer actor, esta es la lectura de un solo
vértice. Las letras que no cierran un tramo se acumulan por máximo. -/
def medidas (i : Actor) : Diario → List Nat
  | [] => []
  | (j,h)::s => if j=i then
      if cabezaDe s=some i then subirDato h (medidas i s) else h::medidas i s
    else medidas i s

def conFinal (j : Actor) : Pista → List Nat
  | [] => []
  | (h,z)::p =>
    if z.evento.finaliza || z.evento.cede j then h::conFinal j p
    else subirDato h (conFinal j p)

inductive Asigna (i : Actor) : Diario → Lista → Pista → Prop where
  | nil : Asigna i [] [] []
  | propio {s : Diario} {l : Lista} {p : Pista} {d h : Nat} :
      Asigna i s l p → Asigna i ((i,h)::s) (⟨d,evento i s⟩::l) ((h,⟨d,evento i s⟩)::p)
  | otro {s : Diario} {l : Lista} {p : Pista} {d h : Nat} {j : Actor} : j≠i →
      Asigna i s l p → Asigna i ((j,h)::s) (⟨d,evento j s⟩::l) p

variable {i j : Actor} {s : Diario} {l : Lista} {p : Pista} {h : Nat}

theorem asignar (i : Actor) (u : l.map Senal.evento=anotar s) : ∃ p, Asigna i s l p := by
  induction s generalizing l with
  | nil =>
    have e : l=[] := List.map_eq_nil_iff.mp u
    exact ⟨[],by rw [e];exact .nil⟩
  | cons a s ih =>
    obtain ⟨j,h⟩ := a
    cases l with
    | nil => contradiction
    | cons z l =>
      obtain ⟨d,e⟩ := z
      obtain ⟨eq,t⟩ := List.cons.inj u
      change e=evento j s at eq
      subst e
      obtain ⟨_,v⟩ := ih t
      rcases eq_or_ne j i with rfl|r
      · exact ⟨_,.propio v⟩
      exact ⟨_,.otro r v⟩

theorem Asigna.fechada (q : Asigna i s l p) : p.map Prod.snd=reparto i l := by
  induction q with
  | nil => rfl
  | propio _ ih => simpa [reparto,evento] using ih
  | otro ne _ ih => simpa [reparto,evento,ne] using ih

theorem Asigna.en_rango (q : Asigna i s l p) (m : Reflejo.Rango s) :
    ∀ z ∈ p, 1≤z.1 ∧ z.1≤3 := by
  induction q with
  | nil => simp
  | propio _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨m _ List.mem_cons_self,ih (fun _ h => m _ (List.mem_cons_of_mem _ h))⟩
  | otro _ _ ih => exact ih (fun _ h => m _ (List.mem_cons_of_mem _ h))

theorem Asigna.autores (q : Asigna i s l p) :
    ∀ z ∈ p, z.2.evento.actor=i ∧ z.2.evento.cede i=true := by
  induction q with
  | nil => simp
  | @propio s _ _ _ _ _ ih =>
    have eq : primero i i s=i := (primero_dos _ _ _).elim id id
    exact List.forall_mem_cons.mpr ⟨⟨rfl,decide_eq_true eq⟩,ih⟩
  | otro _ _ ih => exact ih

theorem Asigna.vacia (q : Asigna i s l p) (n : tiene i s=false) : p=[] := by
  induction q with
  | nil => rfl
  | propio => simp [tiene] at n
  | otro ne _ ih => exact ih (by simpa [tiene,ne] using n)

theorem Asigna.ultima (q : Asigna i s l p) (n : tiene i s=true) :
    ∃ r z, p=r++[z] ∧ z.2.evento.finaliza=true ∧ ∀ u ∈ r, u.2.evento.finaliza=false := by
  induction q with
  | nil => contradiction
  | @propio s l p d h q ih =>
    cases e : tiene i s with
    | false =>
      rw [q.vacia e]
      exact ⟨[],_,rfl,by simp [evento,e],by simp⟩
    | true =>
      obtain ⟨r,z,rfl,v,t⟩ := ih e
      exact ⟨(h,⟨d,evento i s⟩)::r,z,rfl,v,
        List.forall_mem_cons.mpr ⟨by simp [evento,e],t⟩⟩
  | otro ne _ ih => exact ih (by simpa [tiene,ne] using n)

theorem cerrar (s : Diario) (n : i≠j) :
    ((evento i s).finaliza || (evento i s).cede j)=true ↔
    cabezaDe (observar i j s)≠some i := by
  cases t : tiene i s with
  | false => simp [evento,t,sin_primero t j]
  | true =>
    rw [cabeza_primero _ _ _ t]
    rcases primero_dos s i j with a|a <;> simp [evento,t,a,n,n.symm]

theorem Asigna.medida (q : Asigna i s l p) (n : i≠j) :
    conFinal j p = medidas i (observar i j s) := by
  induction q with
  | nil => rfl
  | @propio s _ p d h _ ih =>
    have e : observar i j ((i,h)::s)=(i,h)::observar i j s := by simp [observar]
    rw [e,medidas,conFinal,ih,ite_eq_left rfl]
    simp only [cerrar s n,ite_not]
  | @otro s _ _ d h k ne _ ih =>
    by_cases t : k=j
    · have e : observar i j ((k,h)::s)=(k,h)::observar i j s := by simp [observar,t]
      rw [e,medidas,ite_eq_right ne,ih]
    have e : observar i j ((k,h)::s)=observar i j s := by simp [observar,ne,t]
    rw [e,ih]

theorem quita_fin (j : Actor) {z : Punto} (e : z.2.evento.finaliza=true)
    (f : ∀ x ∈ p, x.2.evento.finaliza=false) :
    (conFinal j (p++[z])).dropLast = alturas j p := by
  suffices ∃ k, conFinal j (p++[z])=alturas j p ++ [k] by
    obtain ⟨k,t⟩ := this
    simp [t]
  induction p with
  | nil => exact ⟨z.1,by simp [conFinal,e,alturas]⟩
  | cons w p ih =>
    obtain ⟨u,t⟩ := List.forall_mem_cons.mp f
    obtain ⟨k,q⟩ := ih t
    rw [List.cons_append,conFinal,alturas,u,Bool.false_or,q]
    split
    · exact ⟨k,rfl⟩
    cases alturas j p with
    | nil => exact ⟨max w.1 k,rfl⟩
    | cons => exact ⟨k,rfl⟩

theorem quita_entrega (j : Actor) {z : Punto} (e : z.2.evento.finaliza=true)
    (f : ∀ x ∈ p, x.2.evento.finaliza=false) :
    entrega j ((p++[z]).map Prod.snd) = fotos j p ++ [z.2] := by
  induction p with
  | nil => simp [entrega,fotos,e]
  | cons w p ih =>
    obtain ⟨u,t⟩ := List.forall_mem_cons.mp f
    unfold entrega fotos at *
    simp only [List.cons_append,List.map_cons,List.filter_cons,u,Bool.false_or]
    rw [ih t]
    split <;> rfl

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.Asigna.medida
#print axioms Particion592.Interaccion.Arboles.quita_fin
