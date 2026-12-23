#import <Foundation/Foundation.h>
#include "counting.h"
@interface Mine : NSObject
- (long)more;
@end
@implementation Mine
- (long)more { return 7; }
@end
int main(void) {
    @autoreleasepool {
        id c = (__bridge_transfer id)(void *)counter();
        long a = [(Mine *)c more], b = [(Mine *)c more];
        printf("%ld %ld %d %ld\n", a, b, processors() == NSProcessInfo.processInfo.processorCount, [[Mine new] more]);
    }
}
