import Dialogos

/-!
# Acoplar las dos vistas de un mismo vértice

Una marca privada debe preceder a todas las marcas aún posibles en la
vista opuesta. Una doble tiene la misma señal en ambas vistas. La
respuesta a una demanda puede esperar mientras avanza la otra vista.
-/
namespace Particion592.Interaccion
open Prefijos Reflejo

def mezclar : Lista → Lista → Lista
  | [],r => r
  | l,[] => l
  | a::l,b::r =>
      if a.tiempo<b.tiempo then a::mezclar l (b::r)
      else if b.tiempo<a.tiempo then b::mezclar (a::l) r
      else a::mezclar l r
termination_by l r => l.length+r.length
decreasing_by all_goals simp <;> omega

def juntos (l r : Lista) := (mezclar l r).map Senal.evento

variable {V : Type} {l r h k : Lista} {s t : Senal} {u v : V}

def antes (s : Senal) (x : Dialogo V) :=
  ∀ l v, Camino x l v → ∀ a ∈ l, s.tiempo < a.tiempo

theorem sale1 {y : Dialogo V} (a : antes s y) (c : Camino y r v) (l : Lista) :
    juntos (s::l) r = s.evento :: juntos l r := by
  cases r with
  | nil => cases l <;> simp [juntos,mezclar]
  | cons b r =>
    have t := a _ _ c b List.mem_cons_self
    simp only [juntos,mezclar,ite_eq_left t,List.map_cons]

theorem sale2 {x : Dialogo V} (a : antes s x) (c : Camino x l v) (r : Lista) :
    juntos l (s::r) = s.evento :: juntos l r := by
  cases l with
  | nil => simp [juntos,mezclar]
  | cons b l =>
    have t := a _ _ c b List.mem_cons_self
    have z : ¬ b.tiempo<s.tiempo := by omega
    simp only [juntos,mezclar,ite_eq_right z,ite_eq_left t,List.map_cons]

@[simp] theorem salen (l r : Lista) (s : Senal) :
    juntos (s::l) (s::r) = s.evento :: juntos l r := by simp [juntos,mezclar]

/-- El historial ya construido se reconoce en cualquier par de resultados
compatibles con las decisiones tomadas hasta ahora. -/
def Rastro (p : Historia) (x y : Vista V) :=
  ∀ l r u v, x.resto l u → y.resto r v →
    juntos (x.historia++l) (y.historia++r) = p ++ juntos l r

variable {p : Historia} {x y z : Dialogo V} {i a b : Actor}

theorem comienzo (x y : Dialogo V) : Rastro [] (.abierta [] x) (.abierta [] y) :=
  fun _ _ _ _ _ _ => rfl

theorem rastro_izq (q : Rastro p (.abierta h (.marca s x)) (.abierta k y))
    (a : antes s y) :
    Rastro (p++[s.evento]) (.abierta (h++[s]) x) (.abierta k y) := by
  intro l r u v cl cr
  have t := q _ _ _ _ (Camino.marca cl) cr
  rw [sale1 a cr] at t
  simpa [Vista.historia] using t

theorem rastro_der (q : Rastro p (.abierta h x) (.abierta k (.marca s y)))
    (a : antes s x) :
    Rastro (p++[s.evento]) (.abierta h x) (.abierta (k++[s]) y) := by
  intro l r u v cl cr
  have t := q _ _ _ _ cl (Camino.marca cr)
  rw [sale2 a cl] at t
  simpa [Vista.historia] using t

theorem rastro_dos (q : Rastro p (.abierta h (.marca s x)) (.abierta k (.marca s y))) :
    Rastro (p++[s.evento]) (.abierta (h++[s]) x) (.abierta (k++[s]) y) := by
  intro l r u v cl cr
  have t := q _ _ _ _ (Camino.marca cl) (Camino.marca cr)
  simpa [Vista.historia] using t

theorem rastro_fin (q : Rastro p (.abierta h (.termina s v)) (.abierta k (.termina s v))) :
    Rastro (p++[s.evento]) (.cerrada (h++[s]) v) (.cerrada (k++[s]) v) := by
  intro l r a b cl cr
  have t := q [s] [s] v v Camino.termina Camino.termina
  have h1 : l=[] := cl.1
  have h2 : r=[] := cr.1
  simpa [Vista.historia,h1,h2] using t

/-- Se distingue el actor i y se fijan sus dos compañeros a y b, en ese
orden. Las opciones del Arquitecto se cuantifican universalmente. Las
respuestas del Constructor, existencialmente. -/
inductive Acopla (i a b : Actor) : Dialogo V → Dialogo V → Prop where
  | fin {s : Senal} {v : V} : s.evento.actor=i → s.evento.finaliza=true →
      Acopla i a b (.termina s v) (.termina s v)
  | izq {s : Senal} {x y : Dialogo V} : s.evento.actor=i → s.evento.finaliza=false →
      s.evento.cede a=true → s.evento.cede b=false → antes s y → Acopla i a b x y →
      Acopla i a b (.marca s x) y
  | der {s : Senal} {x y : Dialogo V} : s.evento.actor=i → s.evento.finaliza=false →
      s.evento.cede a=false → s.evento.cede b=true → antes s x → Acopla i a b x y →
      Acopla i a b x (.marca s y)
  | ambas {s : Senal} {x y : Dialogo V} : s.evento.actor=i → s.evento.finaliza=false →
      s.evento.cede a=true → s.evento.cede b=true → Acopla i a b x y →
      Acopla i a b (.marca s x) (.marca s y)
  | pide1 {I : Type} {f : I → Dialogo V} {y : Dialogo V} :
      (∀ u, Acopla i a b (f u) y) → Acopla i a b (.elige I f) y
  | pide2 {I : Type} {f : I → Dialogo V} {x : Dialogo V} :
      (∀ u, Acopla i a b x (f u)) → Acopla i a b x (.elige I f)
  | da1 {I : Type} {f : I → Dialogo V} {n : Nonempty I} {y : Dialogo V} (u : I) :
      Acopla i a b (f u) y → Acopla i a b (.responde I n f) y
  | da2 {I : Type} {f : I → Dialogo V} {n : Nonempty I} {x : Dialogo V} (u : I) :
      Acopla i a b x (f u) → Acopla i a b x (.responde I n f)

abbrev Duo (V : Type) := Vista V × Vista V

def Enlaza (i a b : Actor) (p : Historia) (d : Duo V) :=
  Rastro p d.1 d.2 ∧ match d with
  | (.abierta _ x,.abierta _ y) => Acopla i a b x y
  | (.cerrada _ u,.cerrada _ v) => u=v
  | _ => False

def Baja (s t : Duo V) := Paso s.1 t.1 ∨ (s.1=t.1 ∧ Paso s.2 t.2)

theorem buena : WellFounded (@Baja V) := by
  constructor
  rintro ⟨x,y⟩
  induction x using fundada.induction generalizing y with
  | h x ix =>
    induction y using fundada.induction with
    | h y iy =>
      apply Acc.intro
      rintro ⟨a,b⟩ (h|⟨e,h⟩)
      · exact ix a h b
      change a=x at e
      subst a
      exact iy b h

def agrega (p : Historia) : Option Evento → Historia
  | none => p
  | some e => p++[e]

def cambia (a : Actor) : Option Evento → Bool
  | none => false
  | some e => e.finaliza || e.cede a

def sigue : Option Evento → Bool
  | none => true
  | some e => !e.finaliza

def actua (i a b : Actor) : Option Evento → Prop
  | none => True
  | some e => e.actor=i ∧ (e.finaliza=true ∨ e.cede a=true ∨ e.cede b=true)

def mantiene (a : Actor) (o : Option Evento) (g : Criterio V) (x y : Vista V) :=
  x.viva=sigue o ∧ (if cambia a o then Favorable (invertir g) y x else Favorable g x y)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.buena
