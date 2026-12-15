import Diaristas

/-!
# De una ejecución legal a la lista física de cada vértice

La acción de terminación forma un bloque propio, posterior a todas
las marcas del vértice. Dos horas iguales en un vértice corresponden
a una misma señal privada.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

variable {s : Diario} {l : Lista} {p : Pista} {z w : Punto} {i j : Actor}
  {t : Partes} {L : Nat}

theorem mismo_evento (a : z.2.evento.actor=i) (b : w.2.evento.actor=i)
    (u : z.2.evento.cede i=true) (v : w.2.evento.cede i=true)
    (k : z.2.evento.finaliza=false) (r : w.2.evento.finaliza=false)
    (pz : privada z.2.evento) (pw : privada w.2.evento)
    (g : eje z.2.evento=eje w.2.evento) (e : z.2.tiempo=w.2.tiempo) : z.2=w.2 := by
  have t : z.2.evento.cede=w.2.evento.cede := by
    funext j
    by_cases n : j=i
    · subst j;exact u.trans v.symm
    exact Bool.eq_iff_iff.mpr ((ve_privada pz a n).trans (by
      rw [g];exact (ve_privada pw b n).symm))
  obtain ⟨_,⟨m,⟨_,_,_⟩⟩⟩ := z
  obtain ⟨_,⟨n,⟨_,_,_⟩⟩⟩ := w
  dsimp only at a b k r e t
  simp only [a,b,k,r,e,t]

theorem presente_legal {s : Prefijos.Estado} {l : Historia} {e : Evento}
    (h : Lectura s l) (m : e∈l) : ∃ q : Prefijos.Estado, q.legal e := by
  induction h with
  | vacia => contradiction
  | mas t _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,t⟩
    exact ih m

theorem autor_cede {s : Prefijos.Estado} {e : Evento} (h : s.legal e)
    (a : e.actor=i) (n : e.finaliza=false) : e.cede (izq i)=true ∨ e.cede (der i)=true := by
  rcases h.2 with u|⟨k,ne,_,v⟩
  · rw [u] at n;contradiction
  rw [a] at ne
  rcases alternativas i k (Ne.symm ne) with rfl|rfl
  · exact .inl v
  exact .inr v

theorem Asigna.proyecta (q : Asigna i s l p) (v : z ∈ p) : z.2∈l := by
  have h := List.mem_map_of_mem (f:=Prod.snd) v
  rw [q.fechada] at h
  exact (List.mem_filter.mp h).1

theorem Asigna.ordenada (q : Asigna i s l p) (h : l.Pairwise acotadasPor) :
    p.Pairwise (fun z w => acotadasPor z.2 w.2) := by
  apply List.pairwise_map.mp
  rw [q.fechada]
  exact h.filter _

structure Local (i : Actor) (p : Pista) (z : Punto) (L : ℕ) : Prop where
  serie : Serie i (izq i) (der i) L p
  interno : Interno 4 p
  actor : z.2.evento.actor=i
  fin : z.2.evento.finaliza=true
  corto : z.2.tiempo<L
  despues : ∀ w ∈ p, w.2.tiempo < z.2.tiempo

theorem local_de_diario (q : Asigna i s (sellos 0 t) (p++[z]))
    (le : t.length ≤ L) (m : Reflejo.Rango s)
    (g : Lectura Prefijos.inicial (concatenar t))
    (e : z.2.evento.finaliza=true) (f : ∀ w ∈ p, w.2.evento.finaliza=false) :
    Local i p z L := by
  have entero : ∀ w ∈ p++[z], ∃ y : Prefijos.Estado, y.legal w.2.evento := by
    intro w hw
    apply presente_legal g
    rw [← sellos_sin_tiempo 0 t]
    exact List.mem_map_of_mem (q.proyecta hw)
  have a : ∀ w ∈ p++[z], w.2.tiempo<L := by
    intro w hw
    have b := (sello_hora (q.proyecta hw)).2
    omega
  have z0 : z ∈ p++[z] := by simp
  have l : ∀ w ∈ p, w ∈ p++[z] := fun _ h => List.mem_append_left _ h
  obtain ⟨prim,_,ult⟩ := List.pairwise_append.mp (q.ordenada (horas_en_orden _ _))
  refine ⟨⟨?_,?_⟩,?_,(q.autores _ z0).1,e,a _ z0,?_⟩
  · intro w hw
    have i1 := l _ hw
    obtain ⟨_,legal⟩ := entero w i1
    have act := (q.autores _ i1).1
    exact ⟨(q.en_rango m _ i1).1,a _ i1,act,f _ hw,autor_cede legal act (f _ hw)⟩
  · suffices ∀ r : Pista, r ⊆ p → r.Pairwise (fun z w => acotadasPor z.2 w.2) →
        r.Pairwise (Orden (izq i) (der i)) from this p (List.Subset.refl _) prim
    intro r sub h
    induction r with
    | nil => exact .nil
    | cons y r ih =>
      obtain ⟨s,u⟩ := List.pairwise_cons.mp h
      refine .cons ?_ (ih (fun w hw => sub (List.mem_cons_of_mem _ hw)) u)
      intro w hw
      have y0 := sub List.mem_cons_self
      have w0 := sub (List.mem_cons_of_mem _ hw)
      obtain ⟨y1,y2⟩ := q.autores y (l y y0)
      obtain ⟨w1,w2⟩ := q.autores w (l w w0)
      rcases s w hw with lt|⟨j,k,g,eq⟩
      · exact .inl lt
      exact .inr ⟨mismo_evento y1 w1 y2 w2 (f _ y0) (f _ w0) j k g eq,privada_sola y1 j⟩
  · intro w hw
    exact Nat.lt_succ_of_le (q.en_rango m _ (l _ (List.mem_of_mem_tail hw))).2
  intro w hw
  rcases ult w hw z List.mem_cons_self with lt|⟨_,r,_⟩
  · exact lt
  obtain ⟨_,g⟩ := entero _ z0
  exact (Bool.false_ne_true ((simple_y_no_fin g r).symm.trans e)).elim

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.local_de_diario
