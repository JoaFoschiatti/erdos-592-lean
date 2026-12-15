import ListasActivas
import Aportes

/-!
# El proceso auxiliar de una lista de longitud épsilon

Se fija una sola ley auxiliar para cada estado admisible y cada nuevo
presupuesto. Las dos identidades de proyección reúnen todos los
ensayos que se podrían hacer al conservar u omitir el hijo.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Proceso Proyecciones

variable {Q A B : Type} {T : Arbol Q A} {μ : Ultrafilter A}
  {n j : ℕ} {x : Estado T μ n} {C : Cierre T B} {r t : Ord}

def fondo (x : Estado T μ n) (r : Ord) := fuerte x ((n:Ord)+1+r)

theorem fondo.activo (h : fondo x r) : activo x := fuerte_menor h le_self_add

structure Sirve (x : Estado T μ n) (t : Ord) (J : Estado T μ (n+1)) : Prop where
  entrada : J.map proy=x
  despues : J.bind media=x
  sigue : ∀ᶠ y : X T μ (n+1) in J, ∀ᶠ v : A in μ, Bueno y v ((n:Ord)+1+t)

theorem disponible (e : fondo x r) (d : t<r) : ∃ J, Sirve x t J := by
  have l : (n:Ord)+1+t < n+1+r := (add_lt_add_iff_left _).mpr d
  have prop (S) (h : S ∈ x) :
      ∃ y ∈ (univ : Set (X T μ (n+1))), (torre T μ n).fuerza y ((n:Ord)+1+t) ∧
        proy y ∈ S ∧ S ∈ media y := by
    obtain ⟨y,p,u,k⟩ := auxiliar e l h
    exact ⟨y,mem_univ _,k.mono (fun _ g => g.2.1),p,u⟩
  obtain ⟨J,p,u,l⟩ := Proyecciones.ordinaria prop
  refine ⟨J,p,u,?_⟩
  filter_upwards [l _ univ_mem] with y hy
  exact hy.2.2.mono (fun _ v => ⟨v.1,v.2.1,v.2.2.2⟩)

def recurso (e : fondo x r) (d : t<r) := (disponible e d).choose

theorem servicio (e : fondo x r) (d : t<r) : Sirve x t (recurso e d) :=
  (disponible e d).choose_spec

variable {J : Estado T μ (n+1)}

theorem Sirve.cuida (s : Sirve x t J) {P : Set (X T μ n)} (p : P ∈ x) :
    ∀ᶠ y : X T μ (n+1) in J, proy y ∈ P ∧ ∀ᶠ v : A in μ, Bueno y v ((n:Ord)+1+t) ∧ P ∈ hijo y v := by
  have a : P ∈ J.map proy := by rwa [s.entrada]
  have b : P ∈ J.bind media := by rwa [s.despues]
  have d : ∀ᶠ y : X T μ (n+1) in J, P ∈ media y := b
  filter_upwards [Ultrafilter.mem_map.mp a,d,s.sigue] with y h u w
  exact ⟨h,w.and u⟩

theorem Sirve.resultado (s : Sirve x t J) {P : Set B} (p : P ∈ terminado C x) :
    ∀ᶠ y : X T μ (n+1) in J, ∀ᶠ v : A in μ, Bueno y v ((n:Ord)+1+t) ∧ P ∈ terminado C (hijo y v) := by
  filter_upwards [s.cuida (Ultrafilter.mem_map.mp p)] with y hy
  exact hy.2

def saldo {r : Ord} (u : r.ToType) := (Ordinal.ToType.mk.symm u).val

theorem saldo_menor {r : Ord} (u : r.ToType) : saldo u < r := (Ordinal.ToType.mk.symm u).property

theorem por_saldo (e : t<r) : ∃ u : r.ToType, saldo u=t :=
  ⟨Ordinal.ToType.mk ⟨t,e⟩,by simp [saldo]⟩

def consumir (C : Cierre T B) (p : Proceso A) (r : Ord) (x : Estado T μ n) : Proceso B := by
  classical
  exact if r=0 then mudo (terminado C x) else
    if e : fondo x r then elige r.ToType (fun u => consulta (recurso e (saldo_menor u)).toFilter
      fun y => p.ligar (fun v => consumir C p (saldo u) (hijo y v)))
    else imposible
termination_by r
decreasing_by exact saldo_menor _

theorem consumir_cero (C : Cierre T B) (p : Proceso A) (x : Estado T μ n) :
    consumir C p 0 x = mudo (terminado C x) := by rw [consumir,ite_eq_left rfl]

theorem consumir_pos (C : Cierre T B) (p : Proceso A) (r : Ord) (x : Estado T μ n)
    (h : 0<r) (e : fondo x r) :
    consumir C p r x = elige r.ToType (fun u => consulta (recurso e (saldo_menor u)).toFilter
      fun y => p.ligar (fun v => consumir C p (saldo u) (hijo y v))) := by
  rw [consumir,ite_eq_right h.ne',dite_eq_left e]

end Particion592.Interaccion
#print axioms Particion592.Interaccion.disponible
#print axioms Particion592.Interaccion.consumir_pos
