import Avance
import Rondas

/-!
# Turnos de tres partidas con planes adaptativos

Se ordenan los dos compañeros de cada vértice por su nombre. Las reglas
del par se escriben desde la vista que corresponde actuar.
-/
namespace Particion592.Interaccion
open Reflejo Prefijos
variable {V : Type} {i j k : Actor} {s : Estado}

def izq (i : Actor) : Actor := if i=0 then 1 else 0
def der (i : Actor) : Actor := if i=2 then 1 else 2

theorem vecinos (i : Actor) : i≠izq i ∧ i≠der i ∧ izq i≠der i := by revert i;decide

theorem alternativas (i j : Actor) (h : i≠j) : j=izq i ∨ j=der i := by
  revert h j i;decide

def cual (d : Duo V) (i j : Actor) := if j=izq i then d.1 else d.2

@[simp] theorem toma_1 (d : Duo V) (i : Actor) : cual d i (izq i)=d.1 := by simp [cual]
@[simp] theorem toma_2 (d : Duo V) (i : Actor) : cual d i (der i)=d.2 := by
  simp [cual,Ne.symm (vecinos i).2.2]

abbrev Reglas (V : Type) := Actor → Actor → Criterio V

def Simetria (g : Reglas V) := ∀ i j, i≠j → g j i = invertir (g i j)
def Estado.par (s : Prefijos.Estado) (i j : Actor) := s.turno (menor i j) (mayor i j)

def Par (s : Prefijos.Estado) (g : Reglas V) (i j : Actor) (x y : Vista V) :=
  (Estado.par s i j=i ∧ Favorable (g i j) x y) ∨
  (Estado.par s i j=j ∧ Favorable (g j i) y x)

variable {g : Reglas V} {x y : Vista V}

theorem Par.volver (h : Par s g i j x y) : Par s g j i y x := by
  have e : Estado.par s j i=Estado.par s i j := by
    unfold Estado.par;rw [menor_sim i j,mayor_sim i j]
  unfold Par
  rw [e];exact Or.symm h

theorem Par.prolongar (h : Par s g i j x y) (sim : Simetria g) (l : i≠j) :
    ∃ u v a b, x.posible u a ∧ y.posible v b ∧ g i j u v a b := by
  rcases h with h|h
  · exact h.2.prolongar
  obtain ⟨v,u,b,a,hy,hx,w⟩ := h.2.prolongar
  rw [sim i j l] at w
  exact ⟨u,v,a,b,hx,hy,w⟩

theorem Par.fav (h : Par s g i j x y) (a : i≠j) (t : s.toca i)
    (v : x.viva=s.vivo i) (w : y.viva=s.vivo j) :
    Estado.par s i j=i ∧ Favorable (g i j) x y := by
  rcases h with h|⟨q,h⟩
  · exact h
  have u : s.vivo j=true := w.symm.trans (h.activa (v.trans t.1))
  exact (a ((t.2 j (Ne.symm a) u).symm.trans q)).elim

def moverTurno (s : Prefijos.Estado) : Option Evento → Prefijos.Estado
  | none => s
  | some e => trasladar s e

variable {o : Option Evento} {p : Historia}

theorem estado_nuevo (p : Historia) (s : Prefijos.Estado) (o : Option Evento) :
    despues s (agrega p o)=moverTurno (despues s p) o := by
  cases o <;> simp [despues,agrega,moverTurno]

theorem turno_igual (t : actua k (izq k) (der k) o) (n : i≠j) (u : i≠k) (v : j≠k) :
    Estado.par (moverTurno s o) i j = Estado.par s i j := by
  cases o with
  | none => rfl
  | some e =>
    unfold Estado.par
    rw [moverTurno,traslado n,t.1]
    simp [u,v]

theorem turno_nuevo (t : actua i (izq i) (der i) o) (l : i≠j)
    (u : Estado.par s i j=i) :
    Estado.par (moverTurno s o) i j = if cambia j o then j else i := by
  cases o with
  | none => exact u
  | some e =>
    unfold Estado.par at *
    rw [moverTurno,traslado l,t.1,u]
    simp [cambia,Ne.symm l]

theorem conservar_par (sim : Simetria g) (h : i≠j) (t : actua i (izq i) (der i) o)
    (u : Estado.par s i j=i) (m : mantiene j o (g i j) x y) :
    Par (moverTurno s o) g i j x y := by
  have w := turno_nuevo t h u
  have f := m.2
  cases eq : cambia j o with
  | false =>
    rw [eq] at w f
    exact .inl ⟨w,f⟩
  | true =>
    rw [eq] at w f
    exact .inr ⟨w,by rw [sim i j h];exact f⟩

theorem visto_activo {e : Evento} (m : mantiene j (some e) (g i j) x y)
    (ne : e.finaliza=false) (t : e.cede j=true) : y.viva=true := by
  have w := m.1
  have f := m.2
  simp only [sigue,ne,Bool.not_false] at w
  simp only [cambia,ne,t,Bool.false_or,↓reduceIte] at f
  exact f.activa w

structure Mesa (V : Type) where
  h : Historia
  d : Actor → Duo V

namespace Mesa

def estado (m : Mesa V) : Prefijos.Estado := despues inicial m.h
def lado (m : Mesa V) (i j : Actor) : Vista V := cual (m.d i) i j

def paso (m : Mesa V) (i : Actor) (o : Option Evento) (d : Duo V) : Mesa V :=
  ⟨agrega m.h o,fun j => if j=i then d else m.d j⟩

structure Valida (m : Mesa V) (g : Reglas V) : Prop where
  legal : Lectura inicial m.h
  activo : ∀ i, (m.d i).1.viva=m.estado.vivo i
  juntas : ∀ i, Enlaza i (izq i) (der i) (ver i m.h) (m.d i)
  par : ∀ i j, i≠j → Par m.estado g i j (m.lado i j) (m.lado j i)

variable {m : Mesa V}

theorem Valida.lado_vivo (h : Valida m g) (i j : Actor) :
    (m.lado i j).viva=m.estado.vivo i := by
  unfold lado cual
  split
  · exact h.activo i
  exact (h.juntas i).al_paso.symm.trans (h.activo i)

theorem Valida.preparada (h : Valida m g) (t : m.estado.toca i)
    (l : i≠j) :
    Estado.par m.estado i j=i ∧ Favorable (g i j) (m.lado i j) (m.lado j i) :=
  (h.par _ _ l).fav l t (h.lado_vivo _ _) (h.lado_vivo _ _)

theorem Valida.local (h : Valida m g) (t : m.estado.toca i) :
    ∃ (o : Option Evento) (d : Duo V), actua i (izq i) (der i) o ∧
      Enlaza i (izq i) (der i) (agrega (ver i m.h) o) d ∧ Baja d (m.d i) ∧
      d.1.viva=sigue o ∧
      ∀ j, i≠j → mantiene j o (g i j) (cual d i j) (m.lado j i) := by
  have f := (h.preparada t (vecinos i).1).2
  have u := (h.preparada t (vecinos i).2.1).2
  rw [lado,toma_1] at f
  rw [lado,toma_2] at u
  obtain ⟨o,d,a,e,l,p,q⟩ := (h.juntas i).mueve ((h.activo i).trans t.1) f u
  refine ⟨o,d,a,e,l,p.1,fun j k => ?_⟩
  rcases alternativas _ _ k with rfl|rfl
  · rw [toma_1];exact p
  rw [toma_2];exact q

end Mesa
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Mesa.Valida.local
