import Mesa

/-!
# Conservación de todos los planes al ejecutar una respuesta física
-/
namespace Particion592.Interaccion
open Prefijos Reflejo
variable {V : Type} {i j : Actor} {g : Reglas V} {s : Prefijos.Estado}
variable {o : Option Evento} {p : Historia}

theorem proyecta (a : actua i (izq i) (der i) o) (p : Historia) :
    ver i (agrega p o)=agrega (ver i p) o := by
  cases o with
  | none => rfl
  | some e => simp [ver,agrega,a.1]

theorem conserva_otro (a : actua i (izq i) (der i) o) (p : Historia) (k : j≠i) :
    ver j (agrega p o)=ver j p := by
  cases o with
  | none => rfl
  | some e => simp [ver,agrega,a.1,Ne.symm k]

theorem vivo_actual (a : actua i (izq i) (der i) o) (v : s.vivo i=true) :
    (moverTurno s o).vivo i=sigue o := by
  cases o with
  | none => exact v
  | some e => simp [moverTurno,trasladar,a.1,sigue]

theorem vivo_otro (a : actua i (izq i) (der i) o) (k : j≠i) (s : Prefijos.Estado) :
    (moverTurno s o).vivo j=s.vivo j := by
  cases o with
  | none => rfl
  | some e => simp [moverTurno,trasladar,a.1,Ne.symm k]

namespace Mesa
variable {m : Mesa V} {d : Duo V}

theorem legal_fin {e : Evento} (h : Lectura s p) (t : (despues s p).legal e) :
    Lectura s (p++[e]) := by
  induction h with
  | vacia => exact .mas t (.vacia _)
  | mas a _ ih => exact .mas a (ih t)

theorem Valida.legitima (h : Valida m g) (u : m.estado.toca i)
    (a : actua i (izq i) (der i) o)
    (f : ∀ j, i≠j → mantiene j o (g i j) (cual d i j) (m.lado j i)) :
    Lectura inicial (agrega m.h o) := by
  cases o with
  | none => exact h.legal
  | some e =>
    refine legal_fin h.legal ⟨by rw [a.1];exact u,?_⟩
    cases en : e.finaliza with
    | true => exact .inl rfl
    | false =>
      have v (j : Actor) (n : i≠j) (c : e.cede j=true) :
          ∃ j, j≠e.actor ∧ (despues inicial m.h).vivo j=true ∧ e.cede j=true :=
        ⟨j,by rw [a.1];exact Ne.symm n,
          (h.lado_vivo j i).symm.trans (visto_activo (f _ n) en c),c⟩
      right
      rcases a.2 with k|k|k
      · exact Bool.noConfusion (en.symm.trans k)
      · exact v _ (vecinos i).1 k
      exact v _ (vecinos i).2.1 k

theorem Valida.progreso (h : Valida m g) (sim : Simetria g) (u : m.estado.toca i) :
    ∃ q, Valida q g ∧ Baja (q.d i) (m.d i) ∧ ∀ j, j≠i → q.d j=m.d j := by
  obtain ⟨o,d,a,e,l,r,f⟩ := h.local u
  let q := m.paso i o d
  have yo : q.d i=d := by simp [q,paso]
  have otro (j) (k : j≠i) : q.d j=m.d j := by simp [q,paso,k]
  have estado : q.estado=moverTurno m.estado o := estado_nuevo m.h inicial o
  refine ⟨q,⟨h.legitima u a f,?_,?_,?_⟩,by rw [yo];exact l,otro⟩
  · intro j
    rw [estado]
    by_cases k : j=i
    · subst j;rw [yo,r,vivo_actual a u.1]
    rw [otro _ k,vivo_otro a k,h.activo]
  · intro j
    have w : q.h=agrega m.h o := rfl
    rw [w]
    by_cases k : j=i
    · subst j;rw [yo,proyecta a];exact e
    rw [otro _ k,conserva_otro a _ k];exact h.juntas _
  · have nuevo (j) (k : i≠j) : Par q.estado g i j (q.lado i j) (q.lado j i) := by
      rw [estado,lado,lado,yo,otro _ (Ne.symm k)]
      exact conservar_par sim k a (h.preparada u k).1 (f _ k)
    intro j k ne
    by_cases l : j=i
    · subst j;exact nuevo _ ne
    by_cases t : k=i
    · subst k;exact (nuevo _ (Ne.symm ne)).volver
    have p := h.par j k ne
    unfold Par at p ⊢
    rw [estado,turno_igual a ne l t,lado,lado,otro _ l,otro _ t]
    exact p

end Mesa
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Mesa.Valida.progreso
