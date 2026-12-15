import Senalizar

/-!
# Alternancias arbitrarias dentro de una fase

Un par de acciones privadas restaura el estado de los turnos. Por
eso basta comprobar el estado a la entrada y las dos acciones para
justificar cualquier número de vueltas.
-/
namespace Particion592.Interaccion.Espina
open Reflejo Prefijos

def simple (i j : Actor) := (P i j 0).evento
def doble (i : Actor) := (D i 0).evento
def fin (i : Actor) := (F i 0).evento

def vueltas (i j : Actor) : Nat → Historia
  | 0 => []
  | n+1 => simple i j :: simple j i :: vueltas i j n

variable {i j k : Actor} {e : Evento} {s t : Estado} {l : Historia}

def retornan (s : Estado) (i j : Actor) :=
  let x := trasladar s (simple i j)
  let y := trasladar x (simple j i)
  s.legal (simple i j) ∧ x.legal (simple j i) ∧
    (∀ v, y.vivo v=s.vivo v) ∧ (∀ v w, y.turno v w=s.turno v w)

theorem restaurar (e : retornan s i j) :
    trasladar (trasladar s (simple i j)) (simple j i)=s := by
  have h := funext e.2.2.1
  have g := funext fun v => funext (e.2.2.2 v)
  exact congrArg₂ Estado.mk h g

theorem poner (g : s.legal e) (t : Prefijos.total (trasladar s e) l) :
    Prefijos.total s (e::l) := ⟨.mas g t.1,t.2⟩

theorem repetir_vueltas (n : Nat) (e : retornan s i j) (v : Prefijos.total s l) :
    Prefijos.total s (vueltas i j n ++ l) := by
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [vueltas,List.cons_append,List.cons_append]
    exact poner e.1 (poner e.2.1 (by rw [restaurar e];exact ih))

theorem completo (e : s.cerrado) : Prefijos.total s [] := ⟨.vacia _,e⟩

def fasesInterior (r m j k w : Nat) :=
  vueltas 0 1 r ++ [simple 0 1,doble 1] ++ (vueltas 0 2 m ++
   [simple 0 2,doble 2] ++ (vueltas 0 1 j ++ [doble 0] ++
   (vueltas 1 2 k ++ [simple 1 2,fin 2] ++ (vueltas 1 0 w ++ [fin 1,fin 0]))))

def fasesExterior (r m k : Nat) :=
  vueltas 0 1 r ++ [doble 0,doble 1] ++ (vueltas 2 0 m ++
    [doble 2,fin 0] ++ (vueltas 1 2 k ++ [fin 1,fin 2]))

def fasesVacias : Historia := [fin 0,fin 1,fin 2]
def fasesUna : Historia := [doble 0,simple 1 2,fin 2,fin 1,fin 0]

local instance decToca (s : Estado) (i : Actor) : Decidable (s.toca i) :=
  by unfold Estado.toca;infer_instance
local instance decLegal (s : Estado) (e : Evento) : Decidable (s.legal e) :=
  by unfold Estado.legal;infer_instance
local instance decCerrado (s : Estado) : Decidable s.cerrado :=
  by unfold Estado.cerrado;infer_instance
local instance decRetorno (s : Estado) (i j : Actor) : Decidable (retornan s i j) :=
  by unfold retornan;infer_instance

theorem interior_valido (r m j k w : Nat) :
    Prefijos.total Prefijos.inicial (fasesInterior r m j k w) := by
  simp only [fasesInterior,List.append_assoc,List.cons_append,List.nil_append]
  repeat first | apply repetir_vueltas _ (by decide) | apply poner (by decide)
  exact completo (by decide)

theorem exterior_valido (r m k : Nat) :
    Prefijos.total Prefijos.inicial (fasesExterior r m k) := by
  simp only [fasesExterior,List.append_assoc,List.cons_append,List.nil_append]
  repeat first | apply repetir_vueltas _ (by decide) | apply poner (by decide)
  exact completo (by decide)

theorem ninguno_valido : Prefijos.total Prefijos.inicial fasesVacias := by
  unfold fasesVacias
  repeat apply poner (by decide)
  exact completo (by decide)

theorem uno_valido : Prefijos.total Prefijos.inicial fasesUna := by
  unfold fasesUna
  repeat apply poner (by decide)
  exact completo (by decide)

theorem ver_vueltas (k i j : Actor) (r : Nat) (ne : i≠j) :
    ver k (vueltas i j r) = if k=i then List.replicate r (simple i j)
      else if k=j then List.replicate r (simple j i) else [] := by
  induction r with
  | zero => simp [ver,vueltas]
  | succ r ih =>
    by_cases e : k=i
    · subst k
      simp only [ver,vueltas,List.filter_cons,simple,P,decide_true,↓reduceIte] at ih ⊢
      simp [ih,ne.symm,List.replicate_succ]
    by_cases f : k=j
    · subst k
      simp only [ver,vueltas,List.filter_cons,simple,P,e,decide_true,↓reduceIte] at ih ⊢
      simp [ih,ne,List.replicate_succ]
    simp only [ver,vueltas,List.filter_cons,simple,P,e,f,↓reduceIte] at ih ⊢
    simp [ih,Ne.symm e,Ne.symm f]

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.interior_valido
