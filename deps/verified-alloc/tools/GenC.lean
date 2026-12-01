import Valloc.C.Alloc
import Valloc.C.Print

/-! Prints the generated section of `alloc.h`. -/

def main : IO Unit := IO.print (Valloc.C.printSections Valloc.C.allocSections)
