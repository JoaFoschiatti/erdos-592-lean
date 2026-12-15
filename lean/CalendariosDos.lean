import TiemposDos

/-!
# Intercambio de los cinco montajes

Los parámetros de cada papel proceden de una partida distinta. Solo se
requieren las ecuaciones entre las dos vistas de esa misma partida.
-/
namespace Particion592.Interaccion.Espina
open Reflejo Prefijos

def dentro2 (u : Bool) : Montaje where
  a := AI u
  b := BI
  c := CI
  ab l t := ∃ r j w, l=aB r j w++[F 0 10] ∧ t=bA r j w++[F 1 9]
  ac l t := ∃ m, l=aC m++[F 0 10] ∧ t=cA m++[F 2 7]
  bc l t := ∃ k, l=bC k++[F 1 9] ∧ t=cB k++[F 2 7]

theorem interior_bien (u : Bool) : (dentro2 u).valido := by
  refine ⟨puesto_AI _,puesto_BI,puesto_CI,?_⟩
  rintro _ _ _ _ _ _ ⟨r,j,w,rfl,rfl⟩ ⟨m,rfl,rfl⟩ ⟨k,rfl,rfl⟩
  exact ⟨_,interior_valido r m j k w,pasos_A _ _ _ _ _,pasos_B _ _ _ _ _,pasos_C _ _ _ _ _⟩

def ultimoDato (s e : Senal) (n : ℕ) := rep n s ++ [e]
def primeroDato (s e : Senal) (n : ℕ) := e :: rep n s

def aBE := ultimoDato (P 0 1 0) (D 0 1)
def aCE := primeroDato (P 0 2 3) (D 0 1)
def bAE := ultimoDato (P 1 0 0) (D 1 2)
def bCE := primeroDato (P 1 2 6) (D 1 2)
def cAE := ultimoDato (P 2 0 3) (D 2 4)
def cBE := primeroDato (P 2 1 6) (D 2 4)

def exterior : Montaje where
  a := AE
  b := BE
  c := CE
  ab l t := ∃ r, l=aBE r++[F 0 5] ∧ t=bAE r++[F 1 7]
  ac l t := ∃ m, l=aCE m++[F 0 5] ∧ t=cAE m++[F 2 8]
  bc l t := ∃ k, l=bCE k++[F 1 7] ∧ t=cBE k++[F 2 8]

theorem entre_extremos {p d q f : Senal} (r s : ℕ)
    (a : p.tiempo<d.tiempo) (b : p.tiempo<q.tiempo)
    (c : q.tiempo<f.tiempo) :
    juntos (ultimoDato p d r++[f]) (primeroDato q d s++[f]) =
      List.replicate r p.evento ++ d.evento :: (List.replicate s q.evento ++ [f.evento]) := by
  simp only [ultimoDato,primeroDato,List.append_assoc,List.cons_append,List.nil_append]
  rw [pasarIzq,salen,pasarDer,ultima]
  · simp [c]
  intro t h
  rcases List.mem_cons.mp h with rfl|u
  · exact a
  rcases List.mem_append.mp u with u|u
  · rw [(List.mem_replicate.mp u).2]
    exact b
  rw [List.mem_singleton.mp u]
  exact b.trans c

theorem exterior_bien : exterior.valido := by
  refine ⟨puestos_ext.1,puestos_ext.2.1,puestos_ext.2.2,?_⟩
  rintro _ _ _ _ _ _ ⟨r,rfl,rfl⟩ ⟨m,rfl,rfl⟩ ⟨k,rfl,rfl⟩
  refine ⟨_,exterior_valido r m k,?_,?_,?_⟩
  all_goals
    simp only [aBE,aCE,bAE,bCE,cAE,cBE]
    rw [entre_extremos _ _ (by decide) (by decide) (by decide)]
    simp [fasesExterior,ver_unir,ver_cons,ver_nil,ver_vueltas,simple,P,doble,D,fin,F]

def sin : Montaje where
  a := A0
  b := B0
  c := C0
  ab l t := l=[F 0 0] ∧ t=[F 1 1]
  ac l t := l=[F 0 0] ∧ t=[F 2 2]
  bc l t := l=[F 1 1] ∧ t=[F 2 2]

theorem sin_bien : sin.valido := by
  refine ⟨sin_marcar.1,sin_marcar.2.1,sin_marcar.2.2,?_⟩
  rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  refine ⟨_,ninguno_valido,?_,?_,?_⟩ <;> rw [ultima] <;> rfl

def uno : Montaje where
  a := A1
  b := B1
  c := C1
  ab l t := l=[D 0 0,F 0 4] ∧ t=[F 1 3]
  ac l t := l=[D 0 0,F 0 4] ∧ t=[F 2 2]
  bc l t := l=[P 1 2 1,F 1 3] ∧ t=[F 2 2]

theorem uno_bien : uno.valido := by
  refine ⟨puestos_uno.1,puestos_uno.2.1,puestos_uno.2.2,?_⟩
  rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  refine ⟨_,uno_valido,?_,?_,(by rw [ultima];rfl)⟩
  · rw [salen,ultima];rfl
  simp [juntos,mezclar,P,F]
  rfl

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.interior_bien
#print axioms Particion592.Interaccion.Espina.exterior_bien
