import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s11 : Sector := tomaSector% "datos/U-s11.sec"
private theorem s11f0 : s11.bien maestro := by decide +kernel
private theorem s11f1 : s11.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s11f2 : s11.busca maestro s11.grupo.t.a s11.grupo.d.a s11.grupo.a := by decide +kernel
private theorem s11f3 : s11.busca maestro s11.grupo.t.b s11.grupo.d.b s11.grupo.l := by decide +kernel
private theorem s11f4 : s11.busca maestro s11.grupo.t.c s11.grupo.d.c s11.grupo.c := by decide +kernel
private theorem s11f5 : enlaza maestro s11.grupo.t s11.grupo.d 1 s11.grupo.u := by decide +kernel
private theorem s11f6 : enlaza maestro s11.grupo.t s11.grupo.d 2 s11.grupo.v := by decide +kernel
private theorem s11f7 : enlaza maestro s11.grupo.t s11.grupo.d 3 s11.grupo.w := by decide +kernel
private theorem s11f8 : exporta maestro s11.grupo.k s11.grupo.t s11.grupo.p := by decide +kernel

private theorem control11 : Completa maestro s11 :=
  ⟨s11f0,s11f1,s11f2,s11f3,s11f4,s11f5,s11f6,s11f7,s11f8⟩

noncomputable def bloque11 : Lote := ⟨s11.grupo.k,s11.grupo.p⟩
theorem valida11 : Lote.vale maestro bloque11 := control11.serie
#print axioms valida11

end Particion592.Nucleo.Superior
