import PasoLectura
import Tabular

/-!
# Determinizar la lectura de una pareja y las tres lecturas de un perfil

Las dos letras iniciales y las dos terminaciones son cuatros. El motor
recibe como entrada solamente las letras internas uno, dos y tres.
-/
namespace Particion592.Verificador
open Reflejo

abbrev Posicion := Actor × Actor × List Plan

def mover (p : Posicion) (k : Nat) : Posicion :=
  (p.2.1,p.1,(p.2.2.flatMap (fun t => leer t p.1 k)).eraseDups)

def lectorBruto (x y : Actor) (l : Plan) : Motor Posicion :=
  ⟨(x,y,[l]),mover,fun p => p.2.2.contains []⟩

def bordes {Q : Type} (p : Motor Q) : Motor Q :=
  ⟨p.corre p.inicio [4,4],p.lee,fun q => p.fin (p.corre q [4,4])⟩

theorem bordes_bien {Q : Type} (p : Motor Q) (w : Palabra) :
    (bordes p).dice w=p.dice ([4,4]++w++[4,4]) := by
  simp only [Motor.dice,Motor.corre_append];rfl

variable {x y : Actor} {l : Plan} {p : Posicion} {w : Palabra} {D : Nat}
  {A : AF} {P : Receta} {j : Papel}

def trazar : Actor → Actor → Palabra → Diario
  | _,_,[] => []
  | i,j,h::t => (i,h)::trazar j i t

theorem datos (x y : Actor) (w : Palabra) : (trazar x y w).map Prod.snd=w := by
  induction w generalizing x y with
  | nil => rfl
  | cons k t ih => rw [trazar,List.map_cons,ih]

theorem turnos (x y : Actor) (w : Palabra) : alterna x y (trazar x y w) := by
  induction w generalizing x y with
  | nil => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | cons k t ih =>
    rw [trazar]
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.getElem_cons_succ,ih y x n (Nat.lt_of_succ_lt_succ hn)]
      split <;> split <;> first | rfl | omega

theorem lectura_correcta (p : Posicion) (w : Palabra) (h : [] ∈ (w.foldl mover p).2.2) :
    ∃ t ∈ p.2.2, interpreta t (trazar p.1 p.2.1 w) := by
  induction w generalizing p with
  | nil => exact ⟨[],h,rfl⟩
  | cons k w ih =>
    obtain ⟨t,m,a⟩ := ih (mover p k) h
    rw [mover] at m
    obtain ⟨s,hs,u⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp m)
    exact ⟨s,hs,leer_fiel u a⟩

def preparar (P : Receta) (x y : Actor) (j : Papel) :=
  bordes (lectorBruto x y (traduccion P 0 1 2 false j))

theorem bien_preparado (h : (preparar P x y j).dice w) :
    Reflejo.acepta P.perfil w x y j := by
  rw [preparar,bordes_bien] at h
  refine ⟨_,⟨turnos x y _,datos x y _⟩,(traduccion_fiel P _ _ _ _ _ _).mp ?_⟩
  obtain ⟨t,u,q⟩ := lectura_correcta (x,y,[traduccion P 0 1 2 false j])
    ([4,4]++w++[4,4]) (List.contains_iff_mem.mp h)
  exact (List.mem_singleton.mp u) ▸ q

def armar (P : Receta) (x y : Actor) (j : Papel) := compilar (preparar P x y j)

theorem armar_bien (h : armar P x y j=some A) (v : Valida w) (u : acepta A w) :
    Reflejo.acepta P.perfil w x y j := bien_preparado ((compilar_bien h v).symm.trans u)

structure Lecturas where
  ab : AF
  ac : AF
  bc : AF
  deriving Inhabited

def tresMaquinas (P : Receta) : Option Lecturas :=
  (armar P 0 1 .activo).bind fun a =>
  (armar P 0 2 .primero).bind fun b =>
  (armar P 1 2 .segundo).map fun c => ⟨a,b,c⟩

theorem tres_bien {f : Lecturas} (h : tresMaquinas P=some f) (v : Valida w)
    (a : acepta f.ab w) (b : acepta f.ac w) (c : acepta f.bc w) : tres P.perfil w := by
  obtain ⟨x,hx,k⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,k⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp k
  exact ⟨armar_bien hx v a,armar_bien hy v b,armar_bien hz v c⟩

def Lecturas.inter (f : Lecturas) := (comun f.ab f.ac).bind (fun d => comun d f.bc)

theorem inter_bien {f : Lecturas} (h : tresMaquinas P=some f) (hz : f.inter=some A)
    (v : Valida w) (a : acepta A w) : tres P.perfil w := by
  obtain ⟨x,e,u⟩ := Option.bind_eq_some_iff.mp hz
  rw [comun_bien u v,comun_bien e v,Bool.and_eq_true,Bool.and_eq_true] at a
  exact tres_bien h v a.1.1 a.1.2 a.2

end Particion592.Verificador
#print axioms Particion592.Verificador.tres_bien
#print axioms Particion592.Verificador.inter_bien
