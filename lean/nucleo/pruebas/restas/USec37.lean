import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s37 : Sector := tomaSector% "datos/U-s37.sec"
private theorem s37f0 : s37.bien maestro := by decide +kernel
private theorem s37f1 : s37.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s37f2 : s37.busca maestro s37.grupo.t.a s37.grupo.d.a s37.grupo.a := by decide +kernel
private theorem s37f3 : s37.busca maestro s37.grupo.t.b s37.grupo.d.b s37.grupo.l := by decide +kernel
private theorem s37f4 : s37.busca maestro s37.grupo.t.c s37.grupo.d.c s37.grupo.c := by decide +kernel
private theorem s37f5 : enlaza maestro s37.grupo.t s37.grupo.d 1 s37.grupo.u := by decide +kernel
private theorem s37f6 : enlaza maestro s37.grupo.t s37.grupo.d 2 s37.grupo.v := by decide +kernel
private theorem s37f7 : enlaza maestro s37.grupo.t s37.grupo.d 3 s37.grupo.w := by decide +kernel
private theorem s37f8 : exporta maestro s37.grupo.k s37.grupo.t s37.grupo.p := by decide +kernel

private theorem control37 : Completa maestro s37 :=
  ⟨s37f0,s37f1,s37f2,s37f3,s37f4,s37f5,s37f6,s37f7,s37f8⟩

noncomputable def bloque37 : Lote := ⟨s37.grupo.k,s37.grupo.p⟩
theorem valida37 : Lote.vale maestro bloque37 := control37.serie
#print axioms valida37

end Particion592.Nucleo.Superior
