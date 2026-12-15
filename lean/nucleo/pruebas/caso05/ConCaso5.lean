import ProCaso5N18
import ProCaso5N19
import ProCaso5N20
import ProCaso5N21
import ProCaso5N22
import ProCaso5N23
import ProCaso5N24
import ProCaso5N25
import ProCaso5N26
import ProCaso5N27
import ProCaso5N28
import ProCaso5N29
import ProCaso5N30
import ProCaso5N31
import ProCaso5N32
import ProCaso5N33
import ProCaso5N34
import ProCaso5N35
import ProCaso5N36
import ProCaso5N37
import ProCaso5N38
import ProCaso5N39
import ProCaso5N40
import ProCaso5N41
import ProCaso5N42
import ProCaso5N43
import ProCaso5N44
import ProCaso5N45
import ProCaso5N46
import LigaCaso5
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)) (Coleccion.rama (Coleccion.rama pg21Banco pg22Banco) (Coleccion.rama pg23Banco pg24Banco))) (Coleccion.rama (Coleccion.rama pg25Banco (Coleccion.rama pg26Banco pg27Banco)) (Coleccion.rama (Coleccion.rama pg28Banco pg29Banco) (Coleccion.rama pg30Banco pg31Banco)))) (Coleccion.rama (Coleccion.rama (Coleccion.rama pg32Banco (Coleccion.rama pg33Banco pg34Banco)) (Coleccion.rama (Coleccion.rama pg35Banco pg36Banco) (Coleccion.rama pg37Banco pg38Banco))) (Coleccion.rama (Coleccion.rama (Coleccion.rama pg39Banco pg40Banco) (Coleccion.rama pg41Banco pg42Banco)) (Coleccion.rama (Coleccion.rama pg43Banco pg44Banco) (Coleccion.rama pg45Banco pg46Banco)))))
noncomputable def universal : Mundo := completar baseL bancosL [pg18extra,pg19extra,pg20extra,pg21extra,pg22extra,pg23extra,pg24extra,pg25extra,pg26extra,pg27extra,pg28extra,pg29extra,pg30extra,pg31extra,pg32extra,pg33extra,pg34extra,pg35extra,pg36extra,pg37extra,pg38extra,pg39extra,pg40extra,pg41extra,pg42extra,pg43extra,pg44extra,pg45extra,pg46extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (acreditar (acreditar (pg18Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg19Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg20Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg21Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg22Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg23Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg24Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))) (acreditar (acreditar (pg25Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg26Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg27Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg28Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg29Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg30Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg31Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))) (acreditar (acreditar (acreditar (pg32Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg33Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg34Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg35Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg36Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg37Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg38Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))) (acreditar (acreditar (acreditar (pg39Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg40Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg41Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg42Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg43Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg44Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg45Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg46Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))))

#trasladar conjuntoP condiciones ordenP "datos/P5.cam" "datos/R5.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso5
